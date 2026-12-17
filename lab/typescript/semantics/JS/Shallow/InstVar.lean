import JS.Shallow.CtorLink

/-!
# Instance variables

A variable of a function may hold an instance that `new C(args)` constructs (`SimNew`,
`simNew_ctor`): `let x = new C(args)` and `const x = new C(args)` declare it (`sim_declNew`), with
the class's prototype for the variable in the function's context (`Fn.protos`), so that calls of
the class's methods on it link like calls on the receiver.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- `new C(args)` for a class constructor at `F` that the name `C` is bound to. -/
theorem evalExpr_new {st : State} {E : EnvLoc} {x : String} {args : List ArrayElem} {F : Loc} {Q : Post Value}
    (hc : lookupValue st E x = some (.object F))
    (h : ArgsK E st args fun vs st1 => (∃ fo c, st1.obj? F = some fo ∧ fo.kind = .closure c ∧
      ∃ k fs, c.kind = .classConstructor k fs) ∧ Total (construct · (.object F) vs (.object F)) Q st1) :
    Total (evalExpr · E (.new (.ident x) args)) Q st := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr]
  apply Total.bind
  refine Total.of_converges (Converges.of_succ (Converges.of_forall fun _ => by
    simp only [evalExpr]; exact run_getBinding_of_lookupValue hc)) ?_
  apply Total.bind
  refine ArgsK.evalArgs (h.mono fun vs st1 _ _ _ ⟨⟨fo, c, hfo, hk, k, fs, hck⟩, ht⟩ => ?_)
  have hic : run (isConstructor (.object F)) st1 = (.ok true, st1) := by
    simp [isConstructor, run_bind, run_getObj hfo, hk, hck]
  refine Total.bind_run (b := true) (fun _ => hic) ?_
  simpa using ht

/-- A constructor in the realm is a class constructor closure in every later world. -/
theorem CtorAt.closure {realm st : State} {F P : Loc} {fields : List ClassField} {code : Code} {cenv : EnvLoc}
    (h : CtorAt realm F P fields code cenv) (hx : Extends realm st) :
    ∃ fo c, st.obj? F = some fo ∧ fo.kind = .closure c ∧ ∃ k fs, c.kind = .classConstructor k fs := by
  obtain ⟨fo, c, hfo, hk, hck, -⟩ := h
  exact ⟨fo, c, (hx.obj F (lt_of_obj? hfo)).trans hfo, hk, _, _, hck⟩

theorem SVal.inst_fieldLoc_ne {st : State} {l m : Loc} {fs : List (PropertyKey × SVal)}
    (h : (SVal.inst fs).Holds st l) (hm : m ∈ (SVal.inst fs).fieldLocs st l) : m ≠ l := by
  obtain ⟨P, ls, -, ho, hf, -, -⟩ := h
  simp only [SVal.fieldLocs, ho, recordObject, propLocs_instProps] at hm
  simp only [objLocs, List.mem_map, List.mem_filter] at hm
  obtain ⟨q, ⟨hq, hob⟩, rfl⟩ := hm
  exact (hf q hq hob).2

section decl

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ] {Δ : Fn ν} {scs : List (Scope ν)}

/-- An expression that constructs a new instance, with the prototype `P` and the fields `F a` of
the value `a` that `f` gives: its object fields are new and it holds no pairs. -/
def SimNew {α : Type} (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option α)
    (F : α → List (PropertyKey × SVal)) (P : Loc) : Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ Extends st st' ∧ st'.host = st.host ∧ ∃ l, v = .object l ∧
      InstAt st' Δ.realm l P (F a) ∧ st.objs.size ≤ l ∧ (∀ m ∈ (SVal.inst (F a)).fieldLocs st' l, st.objs.size ≤ m) ∧
      (SVal.inst (F a)).frozen st' l = [], fun _ _ => False⟩ st

/-- `let x = new C(args)` or `const x = new C(args)` for a variable of the innermost scope, whose
class's prototype `P` the function's context has for it. -/
theorem sim_declNew {α : Type} [DecidableEq ν] {kind : DeclKind} (hk : kind ≠ .var) {sc : Scope ν}
    {sl : Slot ν} (hsl : sl ∈ sc) (hun : sl.init = false) {e : Expr} {f : σ → Option α}
    {F : α → List (PropertyKey × SVal)} {P : Loc} (he : SimNew Δ (sc :: scs) e f F P)
    (hproto : ∀ p ∈ Δ.protos, p.1 = sl.var → p.2 = P)
    (hpin : sl.var ∉ Δ.pins.map Prod.fst) (hfv : sl.var ∉ Δ.frozenVars)
    (upd : σ → α → σ) (hval : ∀ s a, Vars.val (upd s a) sl.var = .inst (F a))
    (hother : ∀ s a y, y ≠ sl.var → Vars.val (upd s a) y = Vars.val s y)
    (hrand : ∀ s a, Vars.rand (upd s a) = Vars.rand s)
    (hf : ∀ fn, e ≠ .function fn) (hc : ∀ n c, e ≠ .class n c) (A : List (Scope ν) → Prop) :
    Sim (ρ := ρ) Δ (sc :: scs) (.decl kind [(.ident (VarNames.name sl.var), some e)])
      (SM.step fun s => (f s).map (upd s)) (sc.initSlot sl.var :: scs) A := by
  intro E es s st ⟨L, hr⟩ hns
  obtain ⟨s', hs'⟩ := step_some hns
  simp only [Option.map_eq_some_iff] at hs'
  obtain ⟨a, ha, rfl⟩ := hs'
  have hm : (SM.step (ρ := ρ) fun s => (f s).map (upd s)) s = .ok () (upd s a) := by simp [SM.step, ha]
  rw [hm]
  refine evalStmt_labeled (evalLabeled_decl (evalDecls_cons hk ?_))
  refine Total.mono (evalNamed_expr hf hc (he L E es s st a hr ha))
    (fun v st1 ⟨hw1, hx1, hh1, l, hv, hinst, hfr, hfl, hz⟩ => ?_) (fun _ _ h => h)
  subst hv
  have hr1 := hr.extend hw1 hx1 hh1
  have hobj' : (Vars.val (upd s a) sl.var).isObj = true := by rw [hval]; rfl
  have hL' : ∀ y, y ≠ sl.var → updL L sl.var l y = L y := fun y hy => by simp [updL, hy]
  have hLx : updL L sl.var l sl.var = l := by simp [updL]
  have hst : Δ.s₀.objs.size ≤ st.objs.size := hr.keeps.objs_size
  obtain ⟨hd, hok, hP, hrl, hrf, -⟩ := hinst
  -- The locations of the old variables are older than the instance's.
  have hold : ∀ y, LiveR Δ (sc :: scs) y → (Vars.val s y).isObj = true → L y < st.objs.size :=
    fun y hy hoy => (hr.holdsR hy hoy).lt hoy
  have holdF : ∀ y, LiveR Δ (sc :: scs) y → ∀ m ∈ (Vars.val s y).fieldLocs st1 (L y), m < st.objs.size := by
    intro y hy m hm
    rw [hr.fieldLocs_eq hx1.obj hy] at hm
    exact hr.fieldLocs_lt hy hm
  have hprem : (Vars.val (upd s a) sl.var).isObj = true →
      (Vars.val (upd s a) sl.var).Holds st1 (updL L sl.var l sl.var) ∧
        Δ.realm.objs.size ≤ updL L sl.var l sl.var ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ updL L sl.var l sl.var ∨ updL L sl.var l sl.var ∈ Δ.owned) ∧
        (sl.var ∉ Δ.frozenVars → Δ.s₀.objs.size ≤ updL L sl.var l sl.var ∨
          updL L sl.var l sl.var ∈ Δ.pins.map Prod.snd) ∧
        (∀ y, Live (sc :: scs) y → (Vars.val s y).isObj = true → (sl.var ∈ Δ.writable ∨ y ∈ Δ.writable) →
          L y ≠ updL L sl.var l sl.var) ∧
        (sl.var ∈ Δ.writable → ∀ p ∈ Δ.temps, updL L sl.var l sl.var ≠ p.1) ∧
        (∀ r, Δ.recv = some r → L r ≠ updL L sl.var l sl.var) ∧
        (∀ y, LiveR Δ (sc :: scs) y → updL L sl.var l sl.var ∉ (Vars.val s y).fieldLocs st1 (L y)) := by
    intro _
    rw [hLx, hval]
    refine ⟨hd, hrl, fun _ => .inl (by omega), fun _ => .inl (by omega), ?_, ?_, ?_, ?_⟩
    · intro y hy hoy _ e
      have := hold y (.inl hy) hoy; lomega
    · intro _ p hp e
      have := lt_of_obj? (hr.temps p hp).1; lomega
    · intro r hrr e
      have := hold r (.inr hrr) (isObj_of_inst (hr.recv r hrr).2.1); lomega
    · intro y hy hm
      have := holdF y hy l hm; lomega
  have hinst' : ∀ fs, Vars.val (upd s a) sl.var = .inst fs →
      (∀ p ∈ Δ.protos, p.1 = sl.var → protoOf st1 (updL L sl.var l sl.var) = some p.2) ∧
      ∀ m ∈ (Vars.val (upd s a) sl.var).fieldLocs st1 (updL L sl.var l sl.var), Δ.realm.objs.size ≤ m ∧
        (sl.var ∈ Δ.writable → Δ.s₀.objs.size ≤ m ∨ m ∈ Δ.owned) ∧ m ≠ updL L sl.var l sl.var ∧
        (∀ y, LiveR Δ (sc :: scs) y → (Vars.val s y).isObj = true →
          L y ≠ m ∧ m ∉ (Vars.val s y).fieldLocs st1 (L y) ∧ m ∉ (Vars.val s y).inner st1 (L y)) ∧
        ∀ p ∈ Δ.temps, m ≠ p.1 := by
    intro fs _
    rw [hLx, hval]
    refine ⟨fun p hp hpx => by rw [hproto p hp hpx]; exact hP, fun m hm => ?_⟩
    have hm' := hfl m hm
    refine ⟨hrf m hm, fun _ => .inl (by omega), SVal.inst_fieldLoc_ne hd hm, fun y hy hoy => ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e; have := hold y hy hoy; lomega
    · intro hm''; have := holdF y hy m hm''; lomega
    · intro hm''
      rw [(hr.deps_eq hx1.obj hx1.intrinsics hy).1] at hm''
      have := SVal.inner_lt (hr.holdsR hy hoy) m hm''; lomega
    · intro p hp e; have := lt_of_obj? (hr.temps p hp).1; lomega
  have hnest : (Vars.val (upd s a) sl.var).isObj = true →
      NestNew Δ L (sc :: scs) s st1 sl.var (Vars.val (upd s a) sl.var) (updL L sl.var l sl.var) := by
    intro _
    rw [NestNew, hval, hLx]
    refine ⟨fun y hy hoy _ hm => ?_, fun m hm => (by simp [SVal.inner] at hm), fun _ => by simp [SVal.inner],
      fun _ _ _ _ hm => (by simp [SVal.inner] at hm)⟩
    rw [show (Vars.val s y).inner st1 (L y) = (Vars.val s y).inner st (L y) from
      SVal.inner_kept (hr.objs y hy hoy).1 hx1.kept] at hm
    have := SVal.inner_lt (hr.objs y hy hoy).1 _ hm
    lomega
  have hfrz : (Vars.val (upd s a) sl.var).isObj = true →
      FrozenNew Δ L (sc :: scs) s st1 sl.var (Vars.val (upd s a) sl.var) (updL L sl.var l sl.var) := by
    intro _
    rw [hval, hLx]
    refine ⟨fun m hm => ?_, fun _ y hy m hm => ?_⟩
    · rcases hm with ⟨hm, -⟩ | hm
      · exact absurd hm hfv
      · rw [hz] at hm; cases hm
    · have hm' : FrozenAt Δ L s st y m := by
        unfold FrozenAt at hm ⊢
        rwa [(hr.deps_eq hx1.obj hx1.intrinsics hy).2.1] at hm
      have hlt := hr.frozenAt_lt hy hm'
      refine ⟨fun e => by subst e; lomega, by simp [SVal.inner], fun hin => ?_⟩
      have := hfl m hin; lomega
  obtain ⟨r, hrE, hlk, hr'⟩ := hr1.declareAt (L' := updL L sl.var l) hsl hun (hother s a) (hrand s a) hL'
    (by rw [hLx, hval]; exact hd.lt rfl) (by rw [hval]; exact hok) hinst' hprem hnest hfrz (.inl hpin)
  rw [SVal.enc_obj hobj', hLx] at hr'
  exact bindPattern_ident hrE hlk (evalDecls_nil ⟨_, hr'⟩)

end decl

section calls

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

omit [VarNames ν] in
/-- The prototypes of a function's instance variables, which are not live when its body starts. -/
theorem protosOk_locals {L : ν → Loc} {s : σ} {st : State} (hrecv : Δ.recv = none)
    (h : ∀ p ∈ Δ.protos, ¬Live scs p.1) : ProtosOk Δ L scs s st := by
  intro p hp hx
  rcases hx with hx | hx
  · exact absurd hx (h p hp)
  · rw [hrecv] at hx; cases hx

/-- A live object variable the body may write is no array inside another variable. -/
theorem RepL.notin_inner_live {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st : State} (h : RepL Δ L Es scs s st)
    {x : ν} (hx : Live scs x) (hob : (Vars.val s x).isObj = true) (hwr : x ∈ Δ.writable) :
    ∀ y, LiveR Δ scs y → y ≠ x → L x ∉ (Vars.val s y).inner st (L y) := by
  rintro y (hy | hy) hne hm
  · exact ((h.nest y hy).1 _ hm).2.2 x hx hob (Ne.symm hne) (.inr hwr) |>.1 rfl
  · obtain ⟨fs, hfs⟩ := (h.recv y hy).2.1
    rw [hfs] at hm; cases hm

/-- An object allocated after the state is shareable in a later world. -/
theorem RepL.frozenSafe_new {L : ν → Loc} {Es : List EnvLoc} {s : σ} {st st' : State} (h : RepL Δ L Es scs s st)
    (hx : Extends st st') {l : Loc} (hl : st.objs.size ≤ l) : FrozenSafe Δ L scs s st' l := by
  have hs := h.keeps.objs_size
  refine ⟨⟨by have := h.realm_s₀.objs_size; lomega, .inl (by lomega)⟩, fun y hy hoy _ => ⟨?_, ?_, ?_⟩⟩
  · intro e; have := (h.holdsR hy hoy).lt hoy; lomega
  · intro hm
    rw [(h.deps_eq hx.obj hx.intrinsics hy).1] at hm
    have := SVal.inner_lt (h.holdsR hy hoy) l hm; lomega
  · intro hm
    rw [(h.deps_eq hx.obj hx.intrinsics hy).2.2] at hm
    have := h.fieldLocs_lt hy hm; lomega

/-- An expression with effects whose value is a new pair that `m` gives, with the state after it. -/
def SimEPair {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr)
    (m : σ → Option ((α × β) × σ)) : Prop :=
  ∀ L E es s st p s', RepL Δ L (E :: es) scs s st → m s = some (p, s') →
    Total (evalExpr · E e) ⟨fun v st' => (∃ l, v = .object l ∧ DenseArray st' l [Enc.enc p.1, Enc.enc p.2]) ∧
      RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st

/-- A call of a method of the object an expression without effects evaluates to, returning a pair. -/
theorem simEPair_method {α β : Type} [Prim α] [Prim β] {recvE : Expr} {name : String} {args : List ArrayElem}
    {m : σ → Option ((α × β) × σ)}
    (h : ∀ L E es s st p s', RepL Δ L (E :: es) scs s st → m s = some (p, s') →
      ∃ xl fv, evalP st E recvE = some (.object xl) ∧ getPropP st xl (.string (ofString name)) = some fv ∧
        ArgsK E st args fun vs st1 => Callable st1 fv ∧
          Total (callFunction · fv (.object xl) vs)
            ⟨fun v st' => (∃ l, v = .object l ∧ DenseArray st' l [Enc.enc p.1, Enc.enc p.2]) ∧
              RepL Δ L (E :: es) scs s' st', fun _ _ => False⟩ st1) :
    SimEPair Δ scs (.call (.member recvE name) args) m := by
  intro L E es s st p s' hr hm
  obtain ⟨xl, fv, hx, hf, hargs⟩ := h L E es s st p s' hr hm
  exact evalExpr_call_memberP hx hf hargs.evalArgs

/-- `e[0]` and `e[1]` of a pair with effects. -/
theorem simE_pairElem {α β γ : Type} [Prim α] [Prim β] [Enc γ] {e : Expr} {m : σ → Option ((α × β) × σ)}
    (h : SimEPair Δ scs e m) (i : Nat) (hi : i < 2) (get : α × β → γ)
    (hget : ∀ p, [Enc.enc p.1, Enc.enc p.2][i]'(by simpa using hi) = Enc.enc (get p) ∧ Enc.ok (get p)) :
    SimE Δ scs (.index e (.num (.ofNat i))) (fun s => (m s).map fun ps => (get ps.1, ps.2)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨p, s''⟩, hp, rfl, rfl⟩ := hm
  refine evalExpr_index (Total.mono (h L E es s st p s'' hr hp) (fun v st1 ⟨⟨l, hv, hd⟩, hr1⟩ => ?_) (fun _ _ h => h.elim))
  subst hv
  exact Total.of_converges (evalP_converges (.num (.ofNat i)) rfl)
    ⟨_, hd.getMemberP_index (by simp) (by simpa using hi), (hget p).1, (hget p).2, hr1⟩

end calls

end JS.Shallow
