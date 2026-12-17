import JS.Shallow.Ctor
import JS.Shallow.Construct
import JS.Shallow.PairField

/-!
# Constructor links

The body of a constructor with scalar parameters that assigns fields once, in the order of the
fields, the values of expressions that read only the parameters (`ctor_run`). The body runs in
the constructor's function environment record, a frame like a call's (`ctorCtx`); each
right-hand side evaluates as its judgment says (`FieldInit`, from `SimPure` for a primitive and
`SimObj` for a new object), from a state the parameters represent, which the writes of the
instance's fields keep (`RepL.scalars`). The instance then holds the assigned values, and the
model of the body, a sequence of steps that each set one field of the receiver's state
(`ctorModel`), gives the same values. `JS.Shallow.CtorInit` runs the construction around it.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

section scalars

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν}

theorem Chain.envs_eq {L : ν → Loc} {s s' : σ} {st st' : State} {Es : List EnvLoc} {scs : List (Scope ν)}
    (h : Chain Δ L s st Es scs) (he : ∀ e, st'.env? e = st.env? e)
    (hb : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl) : Chain Δ L s' st' Es scs := by
  induction h with
  | fn hr =>
    refine .fn ?_
    rw [he, hr]
    congr 2
    exact List.map_congr_left fun sl hsl => (hb sl (by simpa using hsl)).symm
  | blk hr hlt _ ih =>
    refine .blk ?_ hlt (ih fun sl hsl => hb sl (by simp only [List.flatten_cons, List.mem_append]; exact .inr hsl))
    rw [he, hr]
    congr 2
    exact List.map_congr_left fun sl hsl => (hb sl (by simp only [List.flatten_cons, List.mem_append]; exact .inl hsl)).symm

/-- The representation of scopes of scalar variables without a receiver or temporaries holds in
every later world that keeps the environment records and the cells of the caller, for a shallow
state with the same variables. -/
theorem RepL.scalars {L : ν → Loc} {Es : List EnvLoc} {scs : List (Scope ν)} {s : σ} {st : State}
    (h : RepL Δ L Es scs s st) (hsc : ∀ x, Live scs x → (Vars.val s x).isObj = false) (hrecv : Δ.recv = none)
    (htemps : Δ.temps = []) {s' : σ} (hval : ∀ x, Live scs x → Vars.val s' x = Vars.val s x)
    (hrand : Vars.rand s' = Vars.rand s) {st' : State} (hw : World st') (hrx : Extends Δ.realm st')
    (hk : KeepsBut Δ.s₀ st' Δ.owned) (he : ∀ e, st'.env? e = st.env? e) (hhost : st'.host = st.host) :
    RepL Δ L Es scs s' st' := by
  have hsc' : ∀ x, Live scs x → (Vars.val s' x).isObj = false := fun x hx => by rw [hval x hx]; exact hsc x hx
  have hlr : ∀ x, LiveR Δ scs x → Live scs x := by
    rintro x (hx | hx)
    · exact hx
    · rw [hrecv] at hx; cases hx
  have hb : ∀ sl ∈ scs.flatten, bindingOf L s' sl = bindingOf L s sl := by
    intro sl hsl
    simp only [bindingOf]
    by_cases hi : sl.init = true
    · rw [hval sl.var ⟨sl, hsl, rfl, hi⟩]
    · simp [hi]
  refine ⟨h.realmWorld, hw, hrx, hk, h.realm_s₀, h.fresh, h.menv, h.chain.envs_eq he hb, h.nodup,
    fun x hx => (hval x hx).symm ▸ h.oks x hx, ?_, ?_, h.pins, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx ho; rw [hsc' x hx] at ho; cases ho
  · intro x y hx _ ho; rw [hsc' x hx] at ho; cases ho
  · rw [htemps]; intro p hp; cases hp
  · intro x hx
    rw [SVal.inner_scalar (hsc' x hx)]
    exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩
  · intro r hr; rw [hrecv] at hr; cases hr
  · intro x hx m hm; rw [SVal.fieldLocs_nil (hsc' x (hlr x hx))] at hm; cases hm
  · intro p _ hp fs hfs; have := hsc' p.1 (hlr p.1 hp); rw [hfs] at this; cases this
  · intro x hx m hm
    rcases hm with ⟨-, ho, -⟩ | hm
    · rw [hsc' x (hlr x hx)] at ho; cases ho
    · rw [SVal.frozen_of_not_obj (hsc' x (hlr x hx))] at hm; cases hm
  · unfold HostRep; rw [hrand, hhost]; exact h.host

end scalars

/-- `obj.key = e` for an ordinary object with a writable own field `key`, with `obj` without
effects and `e` evaluated after it. -/
theorem total_assign_memberE {st : State} {E : EnvLoc} {obj rhs : Expr} {key : String} {l : Loc}
    {Q : Post Value} (hobj : evalP st E obj = some (.object l))
    (h : Total (evalExpr · E rhs) ⟨fun v st1 => ∃ o old, st1.obj? l = some o ∧ o.kind = .ordinary ∧
      o.extensible = true ∧ o.unmodelled = [] ∧ o.props.lookup (.string (ofString key)) = some (.data old) ∧
      Q.ok v { st1 with objs := st1.objs.set! l { o with props := replaceData o.props (.string (ofString key)) v } },
      Q.throw⟩ st) :
    Total (evalExpr · E (.assign none (.member obj key) rhs)) Q st := by
  apply Total.of_succ
  apply Total.of_succ
  conv => enter [1, k]; rw [evalExpr, evalRef]; simp only [bind_assoc, pure_bind]
  apply Total.bind
  refine ⟨_, evalP_converges obj hobj, ?_⟩
  apply Total.bind
  refine Total.mono h.succ (fun v st1 ⟨o, old, ho, hk, he, hu, hp, hq⟩ => ?_) (fun _ _ h => h)
  refine Total.of_forall (o := (.ok _, _)) (fun _ => ?_) hq
  simp [putRef, putV, run_bind, run_toPropertyKey (v := .string (ofString key)) rfl,
    run_objSet_ordinary ho hk he hu hp]


/-- The `this` binding of the constructor `F` run by `new` from `s`: the instance at
`s.objs.size`. -/
def ctorThis (s : State) (F : Loc) : ThisBinding :=
  { value := some (.object s.objs.size), functionObject := some F, newTarget := .object F }

/-- What `new` makes of the completion of a constructor's body: a returned object, or else the
instance at `O`. -/
def ctorPost (Q : Post Value) (O : Loc) : Post Value :=
  Post.bind Q fun _ result => pure (if (match result with | .object _ => true | _ => false) = true then result else .object O)

/-! ## Field assignments -/

/-- The properties of an instance whose first fields `fs` hold their values, with `ls` the
locations of its object fields, and whose other fields, with the keys `rest`, are `undefined`. -/
def ctorProps (fs : List (PropertyKey × SVal)) (ls : List Loc) (rest : List PropertyKey) : Fields :=
  instProps fs ls ++ rest.map fun k => (k, .data .undefined)

/-- The model of a constructor's body of field assignments: their steps in order. -/
def ctorModel {σ ρ : Type} : List (σ → Option σ) → SM σ ρ Unit
  | [] => SM.skip
  | f :: fs => SM.seq (SM.step f) (ctorModel fs)

/-- The assignments `this.key = e` of a constructor's body, in order. -/
def fieldAssigns : List (String × Expr) → List Stmt
  | [] => []
  | (k, e) :: rest => .expr (.assign none (.member .this k) e) :: fieldAssigns rest

/-- The right-hand side of a field assignment `this.key = e`. -/
def fieldAssignExpr : Stmt → Expr
  | .expr (.assign none (.member .this _) e) => e
  | _ => .this

theorem instProps_append (fs : List (PropertyKey × SVal)) (ls : List Loc) (hlen : ls.length = fs.length)
    (f : PropertyKey × SVal) (l : Loc) : instProps (fs ++ [f]) (ls ++ [l]) = instProps fs ls ++ [(f.1, .data (f.2.enc l))] := by
  simp [instProps, List.zip_append hlen.symm]

theorem objLocs_append (fs : List (PropertyKey × SVal)) (ls : List Loc) (hlen : ls.length = fs.length)
    (f : PropertyKey × SVal) (l : Loc) :
    objLocs (fs ++ [f]) (ls ++ [l]) = objLocs fs ls ++ (if f.2.isObj then [l] else []) := by
  obtain ⟨k, v⟩ := f
  simp only [objLocs, List.zip_append hlen.symm, List.filter_append, List.map_append]
  cases h : v.isObj <;> simp [h]

theorem replaceData_ctorProps {fs : List (PropertyKey × SVal)} {ls : List Loc} {k : PropertyKey}
    {rest : List PropertyKey} (hk : k ∉ fs.map Prod.fst) (hr : k ∉ rest) (w : Value) :
    replaceData (ctorProps fs ls (k :: rest)) k w = instProps fs ls ++ (k, .data w) :: rest.map fun k => (k, .data .undefined) := by
  have h1 : replaceData (instProps fs ls) k w = instProps fs ls := by
    unfold replaceData
    refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
    have : p.1 ≠ k := by
      intro e
      simp only [instProps, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hk (List.mem_map.2 ⟨q.1, (List.of_mem_zip hq).1, e⟩)
    simp [this]
  have h2 : replaceData (rest.map fun k => (k, Property.data .undefined)) k w = rest.map fun k => (k, Property.data .undefined) := by
    unfold replaceData
    simp only [List.map_map]
    refine List.map_congr_left fun k' hk' => ?_
    have : k' ≠ k := fun e => hr (e ▸ hk')
    simp [this]
  simp only [ctorProps, List.map_cons]
  unfold replaceData at h1 h2 ⊢
  simp only [List.map_append, List.map_cons, h1, h2, ↓reduceIte]

theorem lookup_ctorProps {fs : List (PropertyKey × SVal)} {ls : List Loc} {k : PropertyKey}
    {rest : List PropertyKey} (hk : k ∉ fs.map Prod.fst) :
    (ctorProps fs ls (k :: rest)).lookup k = some (.data .undefined) := by
  have h1 : (instProps fs ls).lookup k = none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    simp only [bne_iff_ne, ne_eq]
    intro e
    simp only [instProps, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hk (List.mem_map.2 ⟨q.1, (List.of_mem_zip hq).1, e.symm⟩)
  simp [ctorProps, List.lookup_append, h1, List.lookup]

theorem ctorModel_cases {σ ρ : Type} (fs : List (σ → Option σ)) (s : σ) :
    (∃ s', ctorModel (ρ := ρ) fs s = .ok () s') ∨ ctorModel (ρ := ρ) fs s = .stuck := by
  induction fs generalizing s with
  | nil => exact .inl ⟨s, rfl⟩
  | cons f fs ih =>
    simp only [ctorModel, SM.seq, SM.bind, SM.step]
    cases f s with
    | none => exact .inr rfl
    | some s1 => exact ih s1

/-- A constructor's model that returns its receiver's final state `g s`. -/
theorem runModel_ctorModel {σ ρ α : Type} {fs : List (σ → Option σ)} {s₀ : σ} {onRet : ρ → σ → Option α}
    {g : σ → α} {r : α} (h : runModel (ctorModel fs) s₀ onRet (fun s => some (g s)) = some r) :
    ∃ s', ctorModel (ρ := ρ) fs s₀ = .ok () s' ∧ g s' = r := by
  rcases ctorModel_cases (ρ := ρ) fs s₀ with ⟨s', hs⟩ | hs
  · simp only [runModel, hs, Option.some.injEq] at h
    exact ⟨s', hs, h⟩
  · simp [runModel, hs] at h

section run

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A field's new value: an expression that evaluates, from any state the scopes represent with
the shallow state `s`, to the encoding of `v` in a later world, at a new location that holds it
as a field without pairs for an object. -/
def FieldInit (Δ : Fn ν) (scs : List (Scope ν)) (s : σ) (e : Expr) (v : SVal) : Prop :=
  ∀ L E es st, RepL Δ L (E :: es) scs s st →
    Total (evalExpr · E e) ⟨fun w st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧ v.Ok ∧ ∃ l,
      w = v.enc l ∧ (v.isObj = true → v.FieldHolds st' l ∧ v.fieldFrozen st' l = [] ∧ st.objs.size ≤ l),
      fun _ _ => False⟩ st

theorem FieldInit.ofPure {α : Type} [Slotted α] {e : Expr} {f : σ → Option α} (h : SimPure Δ scs e f) {s : σ}
    {a : α} (ha : f s = some a) : FieldInit Δ scs s e (Slotted.toS a) := by
  intro L E es st hr
  obtain ⟨ev, ok⟩ := h L E es s st a hr ha
  exact Total.of_converges (evalP_converges e ev) ⟨hr.world, Extends.refl st, rfl, (Slotted.ok_iff a).2 ok, 0,
    (Slotted.enc_toS a 0).symm, fun ho => by rw [Slotted.scalar] at ho; cases ho⟩

theorem FieldInit.ofObj {α : Type} [Shape α] {e : Expr} {f : σ → Option α} (h : SimObj Δ scs e f false) {s : σ}
    {a : α} (ha : f s = some a) (hok : (Shape.toS a).Ok)
    (hf : ∀ st l, (Shape.toS a).Holds st l → (Shape.toS a).FieldHolds st l ∧ (Shape.toS a).fieldFrozen st l = []) :
    FieldInit Δ scs s e (Shape.toS a) := by
  intro L E es st hr
  refine Total.mono (h L E es s st a hr ha) (fun w st' ⟨hw, hx, hh, l, hv, hd, hfrom⟩ =>
    ⟨hw, hx, hh, hok, l, by rw [hv, SVal.enc_obj (Shape.obj a)], fun _ => ⟨(hf _ _ hd).1, (hf _ _ hd).2, ?_⟩⟩)
    (fun _ _ h => h)
  rcases hfrom with h1 | ⟨h1, -⟩
  · exact h1
  · cases h1

/-- `[]` for a field holding nested arrays or pairs. -/
theorem FieldInit.emptyNest {α : Type} [Nested α] {s : σ} :
    FieldInit Δ scs s (.array []) (.nest (Nest.of (#[] : Array α))) := by
  intro L E es st hr
  refine evalExpr_array (evalElems_nil ⟨by simp, ?_⟩)
  have hpl : st.intrinsics.arrayPrototype < st.objs.size := hr.world.arrayPrototype_lt
  have hwf : ObjWF { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size
      (literalArray st.intrinsics.arrayPrototype []) := by
    rw [show ([] : List (Option Value)) = ([] : List Value).map some from rfl, literalArray_some]
    exact ObjWF.denseArray hpl (by simp) (by simp)
  have hd : DenseArray { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size [] := by
    simp [DenseArray, State.obj?, literalArray, denseArray, arrayPrefix, denseProps]
  have hel : elemsAt { st with objs := st.objs.push (literalArray st.intrinsics.arrayPrototype []) } st.objs.size = [] :=
    DenseArray.elemsAt hd
  refine ⟨hr.world.pushObj hwf, Extends.pushObj _, rfl, trivial, st.objs.size, rfl, fun _ => ⟨⟨⟨[], hd, rfl, by simp⟩, ?_⟩, ?_, Nat.le_refl _⟩⟩
  · show Nested.innerAt _ _ _ = []
    simp [Nested.innerAt, hel]
  · show Nested.frozenAt _ _ _ = []
    simp [Nested.frozenAt, hel]

/-- The `j`-th assignment `this.key = e` of a constructor's body with the step `f` of its model: it
changes the receiver's fields `F`, of which `e` gives the `j`-th, and no variable of the scopes. -/
def CtorStep (Δ : Fn ν) (scs : List (Scope ν)) (F : σ → List (PropertyKey × SVal)) (j : Nat) (key : String)
    (e : Expr) (f : σ → Option σ) : Prop :=
  ∀ s s', f s = some s' → (∀ x, Live scs x → Vars.val s' x = Vars.val s x) ∧ Vars.rand s' = Vars.rand s ∧
    ∃ v, FieldInit Δ scs s e v ∧ F s' = (F s).set j (.string (ofString key), v)

/-- The assignments of a constructor's body from the `j`-th, with the steps of its model. -/
def CtorSteps (Δ : Fn ν) (scs : List (Scope ν)) (F : σ → List (PropertyKey × SVal)) :
    Nat → List (String × Expr × (σ → Option σ)) → Prop
  | _, [] => True
  | j, (k, e, f) :: rest => CtorStep Δ scs F j k e f ∧ CtorSteps Δ scs F (j + 1) rest

theorem CtorStep.ofPure {α : Type} [Slotted α] {F : σ → List (PropertyKey × SVal)} {j : Nat} {key : String}
    {e : Expr} {g : σ → Option α} (h : SimPure Δ scs e g) (set : σ → α → σ)
    (hset : ∀ s a, F (set s a) = (F s).set j (.string (ofString key), Slotted.toS a))
    (hvars : ∀ s a x, Live scs x → Vars.val (set s a) x = Vars.val s x) (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    CtorStep Δ scs F j key e (fun s => (g s).map (set s)) := by
  intro s s' hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact ⟨hvars s a, hrand s a, _, FieldInit.ofPure h ha, hset s a⟩

theorem CtorStep.ofObj {α : Type} [Shape α] {F : σ → List (PropertyKey × SVal)} {j : Nat} {key : String}
    {e : Expr} {g : σ → Option α} (h : SimObj Δ scs e g false) (hok : ∀ a : α, (Shape.toS a).Ok)
    (hf : ∀ st l (a : α), (Shape.toS a).Holds st l → (Shape.toS a).FieldHolds st l ∧ (Shape.toS a).fieldFrozen st l = [])
    (set : σ → α → σ) (hset : ∀ s a, F (set s a) = (F s).set j (.string (ofString key), Shape.toS a))
    (hvars : ∀ s a x, Live scs x → Vars.val (set s a) x = Vars.val s x) (hrand : ∀ s a, Vars.rand (set s a) = Vars.rand s) :
    CtorStep Δ scs F j key e (fun s => (g s).map (set s)) := by
  intro s s' hs
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hs
  exact ⟨hvars s a, hrand s a, _, FieldInit.ofObj h ha (hok a) (fun st l => hf st l a), hset s a⟩

theorem CtorStep.emptyNest {α : Type} [Nested α] {F : σ → List (PropertyKey × SVal)} {j : Nat} {key : String}
    (set : σ → Array α → σ) (hset : ∀ s, F (set s #[]) = (F s).set j (.string (ofString key), .nest (Nest.of (#[] : Array α))))
    (hvars : ∀ s x, Live scs x → Vars.val (set s #[]) x = Vars.val s x) (hrand : ∀ s, Vars.rand (set s #[]) = Vars.rand s) :
    CtorStep Δ scs F j key (.array []) (fun s => (some #[]).map (set s)) := by
  intro s s' hs
  cases hs
  exact ⟨hvars s, hrand s, _, FieldInit.emptyNest, hset s⟩

end run


theorem recordObject_props (P : Loc) (fs : Fields) : (recordObject P fs).props = fs := rfl

theorem recordObject_with (P : Loc) (fs fs' : Fields) : { recordObject P fs with props := fs' } = recordObject P fs' := rfl

theorem take_set_succ {α : Type} (l : List α) (j : Nat) (x : α) (hj : j < l.length) :
    (l.set j x).take (j + 1) = l.take j ++ [x] := by
  rw [List.take_add_one, List.getElem?_set_self (by simpa using hj)]
  simp [List.take_set_of_le (Nat.le_refl j)]

theorem SVal.enc_valid {st : State} {v : SVal} {l : Loc} (h : v.isObj = true → l < st.objs.size) :
    (v.enc l).Valid st := by
  cases v <;> simp_all [SVal.enc, SVal.isObj, Value.Valid]

theorem instProps_valid {st : State} {fs : List (PropertyKey × SVal)} {ls : List Loc}
    (h : ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.2 < st.objs.size) : ∀ kp ∈ instProps fs ls, kp.2.Valid st := by
  intro kp hkp
  simp only [instProps, List.mem_map] at hkp
  obtain ⟨q, hq, rfl⟩ := hkp
  exact SVal.enc_valid (h q hq)

theorem objLocs_lt {st : State} {fs : List (PropertyKey × SVal)} {ls : List Loc}
    (h : ∀ p ∈ fs.zip ls, p.1.2.isObj = true → p.2 < st.objs.size) : ∀ m ∈ objLocs fs ls, m < st.objs.size := by
  intro m hm
  simp only [objLocs, List.mem_map, List.mem_filter] at hm
  obtain ⟨q, ⟨hq, ho⟩, rfl⟩ := hm
  exact h q hq ho

section run2

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- The field assignments of a constructor's body from the `j`-th, from a state with the first
`j` fields of the instance at `O` assigned: the body completes normally with the instance's
fields holding the values of the receiver's final state in its model. -/
theorem ctor_run {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {O P : Loc} {F : σ → List (PropertyKey × SVal)}
    {ks : List String} (hkeys : ∀ s, (F s).map Prod.fst = ks.map fun k => .string (ofString k))
    (hnd : (ks.map fun k => PropertyKey.string (ofString k)).Nodup)
    (hsc : ∀ (s : σ) x, Live scs x → (Vars.val s x).isObj = false) (hrecv : Δ.recv = none) (htemps : Δ.temps = [])
    (harrow : Δ.arrow = false) (hthis : Δ.this.value = some (.object O)) (hO : Δ.s₀.objs.size ≤ O) (hPO : P < O)
    {Q : Post Value} :
    ∀ (rest : List (String × Expr × (σ → Option σ))) (j : Nat) (s : σ) (st : State) (ls : List Loc),
      rest.map Prod.fst = ks.drop j → CtorSteps Δ scs F j rest →
      RepL Δ L (E :: es) scs s st →
      st.obj? O = some (recordObject P (ctorProps ((F s).take j) ls ((ks.drop j).map fun k => .string (ofString k)))) →
      ls.length = j → j ≤ (F s).length →
      (∀ p ∈ ((F s).take j).zip ls, p.1.2.isObj = true →
        p.1.2.FieldHolds st p.2 ∧ p.1.2.fieldFrozen st p.2 = [] ∧ O < p.2) →
      (objLocs ((F s).take j) ls).Nodup → (∀ p ∈ (F s).take j, p.2.Ok) → O < st.objs.size →
      ctorModel (ρ := ρ) (rest.map fun p => p.2.2) s ≠ .stuck →
      (∀ s' st' ls', ctorModel (ρ := ρ) (rest.map fun p => p.2.2) s = .ok () s' → RepL Δ L (E :: es) scs s' st' →
        st'.obj? O = some (recordObject P (instProps (F s') ls')) → ls'.length = (F s').length →
        (∀ p ∈ (F s').zip ls', p.1.2.isObj = true →
          p.1.2.FieldHolds st' p.2 ∧ p.1.2.fieldFrozen st' p.2 = [] ∧ O < p.2) →
        (objLocs (F s') ls').Nodup → (∀ p ∈ F s', p.2.Ok) → Q.ok (.object O) st') →
      Total (evalStmts · E (fieldAssigns (rest.map fun p => (p.1, p.2.1)))) (StmtPost.ofCall (ctorPost Q O)).post st := by
  have hlenF : ∀ s, (F s).length = ks.length := fun s => by simpa using congrArg List.length (hkeys s)
  intro rest
  induction rest with
  | nil =>
    intro j s st ls hks _ hr ho hls hj hfh hnodup hoks _ _ hQ
    have hjk : ks.length ≤ j := by simpa using hks.symm
    have hjF : (F s).length ≤ j := by rw [hlenF]; exact hjk
    rw [List.take_of_length_le hjF] at ho hfh hnodup hoks
    rw [List.drop_of_length_le hjk] at ho
    refine evalStmts_nil ?_
    show Total (fun _ => pure _) Q st
    refine Total.pure (hQ s st ls rfl hr (by simpa [ctorProps] using ho) (by rw [hls]; omega) hfh hnodup hoks)
  | cons step rest ih =>
    obtain ⟨k, e, f⟩ := step
    intro j s st ls hks hsteps hr ho hls hj hfh hnodup hoks hOlt hns hQ
    obtain ⟨hstep, hsteps'⟩ := hsteps
    simp only [List.map_cons] at hks
    have hjk : j < ks.length := by
      rcases Nat.lt_or_ge j ks.length with h | h
      · exact h
      · rw [List.drop_of_length_le h] at hks; cases hks
    have hks2 := hks
    rw [List.drop_eq_getElem_cons hjk] at hks2
    obtain ⟨hkk, hks'⟩ := List.cons.inj hks2
    have hdrop : ks.drop j = k :: ks.drop (j + 1) := by rw [List.drop_eq_getElem_cons hjk, ← hkk]
    -- The model's step.
    cases hf : f s with
    | none => exact absurd (by simp [ctorModel, SM.seq, SM.bind, SM.step, hf]) hns
    | some s1 =>
    have hns' : ctorModel (ρ := ρ) (rest.map fun p => p.2.2) s1 ≠ .stuck := by
      simpa [ctorModel, SM.seq, SM.bind, SM.step, hf] using hns
    obtain ⟨hvals, hrand, v, hfi, hF1⟩ := hstep s s1 hf
    -- The keys.
    have htake : ((F s).take j).map Prod.fst = (ks.map fun k => PropertyKey.string (ofString k)).take j := by
      rw [List.map_take, hkeys]
    have hknd : PropertyKey.string (ofString k) ∉ (ks.map fun k => PropertyKey.string (ofString k)).take j ∧
        PropertyKey.string (ofString k) ∉ (ks.map fun k => PropertyKey.string (ofString k)).drop (j + 1) := by
      have hdK : (ks.map fun k => PropertyKey.string (ofString k)).drop j =
          PropertyKey.string (ofString k) :: (ks.map fun k => PropertyKey.string (ofString k)).drop (j + 1) := by
        rw [← List.map_drop, hdrop, List.map_cons, List.map_drop]
      have hK := hnd
      rw [← List.take_append_drop j (ks.map fun k => PropertyKey.string (ofString k)), hdK, List.nodup_append] at hK
      exact ⟨fun hm => hK.2.2 _ hm _ List.mem_cons_self rfl, (List.nodup_cons.1 hK.2.1).1⟩
    have hkA : PropertyKey.string (ofString k) ∉ ((F s).take j).map Prod.fst := by rw [htake]; exact hknd.1
    have hkR : PropertyKey.string (ofString k) ∉ (ks.drop (j + 1)).map fun k => PropertyKey.string (ofString k) := by
      rw [List.map_drop]; exact hknd.2
    have hF1take : (F s1).take (j + 1) = (F s).take j ++ [(.string (ofString k), v)] := by
      rw [hF1]; exact take_set_succ _ _ _ (by rw [hlenF]; exact hjk)
    -- The deep step: `this.k = e`.
    refine evalStmts_cons (evalStmt_labeled (evalLabeled_expr (total_assign_memberE (hr.evalP_this harrow hthis)
      (Total.mono (hfi L E es st hr) (fun w st1 hpost => ?_) (fun _ _ h => h.elim)))))
    obtain ⟨hw1, hx1, hh1, hok, l, hwl, hl⟩ := hpost
    have hr1 := hr.extend hw1 hx1 hh1
    have ho1 : st1.obj? O = some (recordObject P (ctorProps ((F s).take j) ls ((ks.drop j).map fun k => .string (ofString k)))) :=
      (hx1.obj O hOlt).trans ho
    rw [hdrop, List.map_cons] at ho1
    refine ⟨_, .undefined, ho1, rfl, rfl, rfl, lookup_ctorProps hkA, ?_⟩
    simp only [recordObject_props, recordObject_with, replaceData_ctorProps hkA hkR]
    -- The state after the write.
    have hfh1 : ∀ p ∈ ((F s).take j).zip ls, p.1.2.isObj = true →
        p.1.2.FieldHolds st1 p.2 ∧ p.1.2.fieldFrozen st1 p.2 = [] ∧ O < p.2 := by
      intro p hp hob
      obtain ⟨h1, h2, h3⟩ := hfh p hp hob
      obtain ⟨h1', h2'⟩ := h1.kept hx1.kept
      exact ⟨h1', h2'.trans h2, h3⟩
    have hlt1 : ∀ p ∈ ((F s).take j).zip ls, p.1.2.isObj = true → p.2 < st.objs.size :=
      fun p hp hob => (hfh p hp hob).1.lt
    have hnewlt : v.isObj = true → l < st1.objs.size := fun hob => (hl hob).1.lt
    let props := instProps ((F s).take j) ls ++ (PropertyKey.string (ofString k), Property.data w) ::
      ((ks.drop (j + 1)).map fun k => PropertyKey.string (ofString k)).map fun k => (k, Property.data .undefined)
    have hOWF : ObjWF st1 O (recordObject P props) := by
      refine ⟨fun q hq => by simp only [recordObject, Option.some.injEq] at hq; subst hq; exact hPO, fun kp hkp => ?_, trivial⟩
      simp only [recordObject, props, List.mem_append, List.mem_cons, List.mem_map] at hkp
      rcases hkp with hkp | rfl | ⟨_, -, rfl⟩
      · exact instProps_valid (fun p hp hob => Nat.lt_of_lt_of_le (hlt1 p hp hob) hx1.objs_size) kp hkp
      · rw [hwl]; exact SVal.enc_valid hnewlt
      · trivial
    obtain ⟨hw2, hrx2⟩ := World.setObj hr1.realmWorld hr1.realm hw1.cells
      (Nat.le_trans hr.realm_s₀.objs_size hO) hOWF
    have hOlt1 : O < st1.objs.size := Nat.lt_of_lt_of_le hOlt hx1.objs_size
    have hk2 := hr1.keeps.setObj (o := recordObject P props) (.inl hO) hOlt1 (fun h => absurd h (Nat.not_lt.2 hO))
    have hr2 := hr1.scalars (hsc s) hrecv htemps (s' := s1) hvals hrand hw2 hrx2 hk2 (fun _ => rfl) rfl
    have hneO : ∀ m, O < m → m ≠ O := fun m h e => by subst e; exact Nat.lt_irrefl _ h
    refine ih (j + 1) s1 _ (ls ++ [l]) hks' hsteps' hr2 ?_ (by simp [hls]) (by rw [hlenF] at hj ⊢; omega) ?_ ?_ ?_ ?_ hns'
      (fun s' st' ls' hm hr' ho' hl' hfh' hnd' hok' => hQ s' st' ls'
        (by simpa [ctorModel, SM.seq, SM.bind, SM.step, hf] using hm) hr' ho' hl' hfh' hnd' hok')
    · rw [obj?_setObj]
      simp only [↓reduceIte, hOlt1]
      rw [hF1take, show recordObject P props = recordObject P (ctorProps ((F s).take j ++ [(.string (ofString k), v)])
        (ls ++ [l]) ((ks.drop (j + 1)).map fun k => .string (ofString k))) by
          simp only [props, ctorProps, instProps_append ((F s).take j) ls (by rw [hls, List.length_take]; omega), hwl,
            List.append_assoc, List.cons_append, List.nil_append]]
    · rw [hF1take, List.zip_append (show ((F s).take j).length = ls.length by rw [hls, List.length_take]; omega)]
      intro p hp hob
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := hfh1 p hp hob
        obtain ⟨h1', h2'⟩ := h1.setObj (o := recordObject P props) (hneO _ h3) (by rw [h2]; exact List.not_mem_nil)
        exact ⟨h1', h2'.trans h2, h3⟩
      · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        obtain ⟨h1, h2, h3⟩ := hl hob
        have hOl : O < l := Nat.lt_of_lt_of_le hOlt h3
        obtain ⟨h1', h2'⟩ := h1.setObj (o := recordObject P props) (hneO _ hOl) (by rw [h2]; exact List.not_mem_nil)
        exact ⟨h1', h2'.trans h2, hOl⟩
    · rw [hF1take, objLocs_append ((F s).take j) ls (by rw [hls, List.length_take]; omega)]
      by_cases hob : v.isObj = true
      · simp only [hob, ↓reduceIte]
        refine List.nodup_append.2 ⟨hnodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun m hm m' hm' => ?_⟩
        simp only [List.mem_singleton] at hm'
        subst hm'
        have := objLocs_lt hlt1 m hm
        have := (hl hob).2.2
        lomega
      · simp only [hob, Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact hnodup
    · rw [hF1take]
      intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hoks p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hok
    · simpa using hOlt1

end run2


theorem fieldAssigns_decls (as : List (String × Expr)) :
    varNames (fieldAssigns as) = [] ∧ functionDecls (fieldAssigns as) = [] ∧ lexicalNames (fieldAssigns as) = [] := by
  induction as with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a as ih =>
    obtain ⟨k, e⟩ := a
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [fieldAssigns, varNames, varNames.stmt, h1]; rfl
    · simp only [fieldAssigns, functionDecls, List.filterMap_cons] at h2 ⊢; exact h2
    · simp only [fieldAssigns, lexicalNames, List.flatMap_cons] at h3 ⊢; exact h3

theorem KeepsBut.toExtends {s s' : State} (h : KeepsBut s s' []) : Extends s s' :=
  ⟨h.objs_size, h.envs_size, fun l hl => h.obj l hl List.not_mem_nil, h.env, h.intrinsics, h.globalEnv⟩

theorem SVal.fieldFrozen_scalar {st : State} {l : Loc} {v : SVal} (h : v.isObj = false) : v.fieldFrozen st l = [] := by
  cases v <;> simp_all [SVal.isObj, SVal.fieldFrozen]

/-- The fixed parts of the run of a constructor's body started by `new` from `s`, with the
constructor `F`, the class environment `cenv`, the earlier world `realm` and the arguments object
at `argsL`: the body owns no object of the caller, and `this` is the instance at `s.objs.size`. -/
def ctorCtx {ν : Type} (s realm : State) (F : Loc) (cenv : EnvLoc) (argsL : Loc) : Fn ν :=
  ⟨s, realm, s.envs.size, cenv, ctorThis s F, argsL, [], [], [], [], false, none, [], [], []⟩


end JS.Shallow
