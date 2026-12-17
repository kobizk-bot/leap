import JS.Types.Safety.Assign
import JS.Logic.Module

/-!
# Function literals

An anonymous function of the fragment evaluates to a new function object holding a closure over
the current environment. The store typing gains the object with the function's type: its code is
typed in the current context, which the environment matches at the facts that hold whenever the
function can be called, and the bindings it assigns are shared.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The store typing with an object typed. -/
def StoreTy.withObj (W : StoreTy) (l : Loc) (d : ObjTy) : StoreTy :=
  { W with objs := fun l' => if l' = l then some d else W.objs l' }

section objs

variable {W : StoreTy} {s : State}

theorem StoreOK.objs_none (hs : StoreOK W s) : W.objs s.objs.size = none := by
  cases h : W.objs s.objs.size with
  | none => rfl
  | some d =>
    obtain ⟨o, ho, _⟩ := hs.objs _ d h
    exact absurd (Logic.lt_of_obj? ho) (Nat.lt_irrefl _)

theorem StoreTy.withObj_ext {l : Loc} {d : ObjTy} (h : W.objs l = none) : W ≼ W.withObj l d :=
  ⟨fun l' d' h' => by
    simp only [StoreTy.withObj]
    split
    · rename_i he; subst he; rw [h] at h'; cases h'
    · exact h', fun _ _ h' => ⟨h', rfl⟩⟩

theorem FlowOK.withObj {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow} {l : Loc} {d : ObjTy}
    (hl : W.objs l = none) (h : FlowOK W s env Γ σ Φ) : FlowOK (W.withObj l d) s env Γ σ Φ := by
  have hw := StoreTy.withObj_ext (d := d) hl
  refine ⟨fun x vt hx => ?_, h.scope, h.types, h.bounds, ?_⟩
  · obtain ⟨l', b, bs, hb, hwl, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    exact ⟨l', b, bs, hb, hwl, hm, hmut, fun v hv t ht => ValueHasType.mono hw _ (hval v hv t ht), hst, hsh⟩
  · obtain ⟨v, hv, ht⟩ := h.this
    exact ⟨v, hv, ValueHasType.mono hw _ ht⟩

theorem ClosureHasType.withObj {c : Closure} {F : Ty} {l : Loc} {d : ObjTy} (hl : W.objs l = none)
    (h : ClosureHasType W s c F) : ClosureHasType (W.withObj l d) s c F := by
  obtain ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, he, hsh⟩ := h
  have he' : FlowOK W s c.env Γc σ (entryFlow []) := he
  exact ⟨f, Γc, F₀, σ, hc, hk, hf, hwf, hwF, hF, hσ, hcl, he'.withObj hl, hsh⟩

theorem ObjOK.withObj {o : Obj} {d d' : ObjTy} {l : Loc} (hl : W.objs l = none) (h : ObjOK W s o d) :
    ObjOK (W.withObj l d') s o d := by
  have hw := StoreTy.withObj_ext (d := d') hl
  cases d with
  | record fs =>
    refine ⟨h.1, h.2.1, h.2.2.1, fun n m t hm => ?_⟩
    have := h.2.2.2 n m t hm
    split at this
    · exact ⟨ValueHasType.mono hw _ this.1, this.2⟩
    · exact this
    · exact this
  | array t =>
    obtain ⟨⟨len, hk, hlen, hel⟩, hp, he, hu, hr⟩ := h
    refine ⟨⟨len, hk, hlen, fun i hi => ?_⟩, hp, he, hu, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, ht⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ ht⟩
    · obtain ⟨hn, v, rfl, ht⟩ := hr k p hkp
      exact ⟨hn, v, rfl, ValueHasType.mono hw _ ht⟩
  | tuple ts =>
    obtain ⟨⟨hk, hlen, hel⟩, hp, he, hu, hr⟩ := h
    refine ⟨⟨hk, hlen, fun i hi => ?_⟩, hp, he, hu, fun k p hkp => ?_⟩
    · obtain ⟨v, hv, ht⟩ := hel i hi
      exact ⟨v, hv, ValueHasType.mono hw _ ht⟩
    · obtain ⟨hn, v, rfl, ht⟩ := hr k p hkp
      exact ⟨hn, v, rfl, ValueHasType.mono hw _ ht⟩
  | function F =>
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    revert h2
    cases o.kind <;> simp only [] <;> first | exact id | exact ClosureHasType.withObj hl
  | builtin name F => exact h
  | intrinsic name => exact h.intrinsic_mono hw rfl

end objs

section closures

variable {W : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- The facts that hold whenever a function can be called hold where it is created, when typed
records hold values of their types. -/
theorem FlowOK.entry_of
    (henvs : ∀ l bs, W.envs l = some bs → (bs.map (·.1)).Nodup ∧ ∃ e, s.env? l = some e ∧
      ∀ x t, (x, t) ∈ bs → ∃ b, e.vars.lookup x = some b ∧ ∀ v, b.value = some v → ValueHasType W v t)
    (himports : ∀ l bs, W.envs l = some bs → ∃ e, s.env? l = some e ∧
      ∀ x t y, e.indirect.lookup x = some (t, y) → ImportOK W s l e bs x t y)
    (h : FlowOK W s env Γ σ Φ) : FlowOK W s env Γ σ (entryFlow []) := by
  refine h.retype (fun i a hi => by simp [entryFlow] at hi) (fun x t hx => by simp [entryFlow] at hx) ?_
  intro x vt l b v t hx hb hv ht
  simp only [entryFlow, Flow.typeOf, List.lookup_nil, hx, Option.map_some, Option.some.injEq] at ht
  subst t
  obtain ⟨l', b', bs, hb', hw, hm, _⟩ := h.vars x vt hx
  obtain ⟨rfl, rfl⟩ := hb.unique hb'
  exact binding_of henvs himports hb hw hm hv

/-- The facts that hold whenever a function can be called hold where it is created. -/
theorem FlowOK.entry (hs : StoreOK W s) (h : FlowOK W s env Γ σ Φ) :
    FlowOK W s env Γ σ (entryFlow []) :=
  FlowOK.entry_of hs.envs hs.imports h

/-- A new closure over `env`, whose code is typed in the context `env` matches, has the
function's type in the store typing that gains it. -/
theorem closureHasType_new {f : Function} {F : Ty} {c : Closure} (hs : StoreOK W s)
    (h : FlowOK W s env Γ σ Φ) (hσ : σ.map (·.1) = Γ.tvars) (hcl : Closed σ) (hwf : Γ.WF)
    (hf : HasFunction Γ f F) (hwF : Γ.wf F = true) (hc : Γ.Covers f.summary.closure) (hg : Grows s s')
    (hcode : c.code = .function f) (henv : c.env = env) (hk : c.kind = closureKindOf f.kind) :
    ClosureHasType (W.withObj s.objs.size (.function (F.subst σ))) s' c (F.subst σ) := by
  have hl := hs.objs_none
  refine ⟨f, Γ, F, σ, hcode, hk, hf, hwf, hwF, rfl, hσ, hcl, ?_, ?_⟩
  · rw [henv]
    exact (hg.flowOK (h.entry hs)).withObj hl
  · intro y hy l bs t hr hw hm
    rw [henv] at hr
    have hr₀ := hg.resolves_back hr
    obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (h.scope y l bs t hr₀ hw hm)
    have hmut : vt.mutable = true := by
      cases hf with
      | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
        have := List.all_eq_true.mp ha y hy
        simpa [hvt] using this
    obtain ⟨l', b, bs', hb, _, _, _, _, _, hsh⟩ := h.vars y vt hvt
    rw [Resolves.unique hr₀ hb.1]
    exact hsh hmut (hc y hy)

/-- Allocating a typed closure object, and objects that are not closures, is a typed step. -/
theorem Step.alloc_closure {F : Ty} {c : Closure} {o : Obj} {f : Function} {sm : Summary}
    {inits : List String} (hs : StoreOK W s) (hg : Grows s s') (hm : s'.modules = s.modules)
    (hcells : Logic.CellsWF s') (ho : s'.obj? s.objs.size = some o) (hk : o.kind = .closure c)
    (hF : ∃ a r ps rest res, F = .fn a r ps rest res)
    (hct : ClosureHasType (W.withObj s.objs.size (.function F)) s' c F)
    (hcode : c.code = .function f) (hfrag : f.inFragment = true)
    (hnew : ∀ l o' c', s'.obj? l = some o' → o'.kind = .closure c' →
      (∃ o'', s.obj? l = some o'' ∧ o''.kind = .closure c') ∨ c' = c) :
    Step W s (W.withObj s.objs.size (.function F)) s' env sm inits where
  ext := StoreTy.withObj_ext hs.objs_none
  ok := by
    have hl := hs.objs_none
    refine ⟨fun l d hd => ?_, fun l bs hb => ?_, hcells, hs.imports_of_envs (StoreTy.withObj_ext hl) hg.envs hg.globalEnv⟩
    · simp only [StoreTy.withObj] at hd
      split at hd
      · rename_i he
        subst he
        cases hd
        refine ⟨o, ho, hF, ?_⟩
        simp only [hk]
        exact hct
      · obtain ⟨o', ho', hok⟩ := hs.objs l d hd
        exact ⟨o', hg.objs l o' ho', (hg.objOK hok).withObj hl⟩
    · obtain ⟨hnd, e, he, hv⟩ := hs.envs l bs hb
      refine ⟨hnd, e, by rw [hg.envs]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb', hbv⟩ := hv x t hm
      exact ⟨b, hb', fun v hv' => ValueHasType.mono (StoreTy.withObj_ext hl) _ (hbv v hv')⟩
  preserves := hg.preserves W hm
  assigns := hg.assigns W env sm inits
  newObjs := fun l d h h' => by
    simp only [StoreTy.withObj] at h
    split at h
    · rename_i he; subst he; cases h
      exact ⟨Nat.le_refl _, fun _ _ h => by cases h⟩
    · rw [h] at h'; cases h'
  newEnvs := fun _ _ h h' => by
    simp only [StoreTy.withObj] at h
    rw [h] at h'; cases h'
  closures := fun hfc l o' c' ho' hk' => by
    rcases hnew l o' c' ho' hk' with ⟨o'', ho'', hk''⟩ | rfl
    · exact hfc l o'' c' ho'' hk''
    · exact ⟨f, hcode, hfrag⟩

end closures

/-- The function object `makeClosure` creates for an arrow function. -/
def arrowObj (f : Function) (env : EnvLoc) (name : JSString) (fp : Loc) : Obj :=
  { kind := .closure { code := .function f, env, kind := .arrow, homeObject := none },
    props := [(.string lengthKey, .data (.number (.ofNat (expectedArgumentCount (match f with
        | .mk _ ps _ _ _ => ps)))) false false),
      (.string (JSString.ofString "name"), .data (.string name) false false)],
    proto := some fp }

theorem run_makeClosure_arrow {s : State} {name : Option String} {ps : List Pattern}
    {r : Option Pattern} {b : List Stmt} {env : EnvLoc} {nm : JSString} :
    run (makeClosure (.mk name ps r b .arrow) env nm) s =
      (.ok (.object s.objs.size),
        { s with objs := s.objs.push (arrowObj (.mk name ps r b .arrow) env nm
                                        s.intrinsics.functionPrototype) }) := by
  simp [makeClosure, run_bind, functionPrototypeOf, intrinsics,
    ordinaryFunctionCreate, arrowObj, Logic.run_map, Logic.run_allocObj]

theorem ValueHasType.of_fn {W : StoreTy} {l : Loc} {d : ObjTy} {t : Ty} (h : W.objs l = some d)
    (hsub : sub d.view t = true) (hfn : ∃ a r ps rest res, t = .fn a r ps rest res) :
    ValueHasType W (.object l) t := by
  obtain ⟨a, r, ps, rest, res, rfl⟩ := hfn
  exact ⟨l, d, rfl, h, hsub⟩

section make

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

theorem LibraryOK.functionPrototype_lt (hl : LibraryOK W s) :
    s.intrinsics.functionPrototype < s.objs.size :=
  hl.exist _ (by simp)

theorem LibraryOK.objectPrototype_lt (hl : LibraryOK W s) :
    s.intrinsics.objectPrototype < s.objs.size := by
  obtain ⟨o, ho, _⟩ := hl.objectProto
  exact Logic.lt_of_obj? ho

/-- Creating a closure of a function of the fragment typed in the current context: a new object
of the function's type, the facts unchanged. -/
theorem makeClosure_out {f : Function} {F : Ty} {nm : JSString} {sm : Summary}
    {inits : List String} (ht : Typed W s env Γ σ Φ) (hfrag : f.inFragment = true)
    (hkind : f.kind = .normal ∨ f.kind = .arrow) (hf : HasFunction Γ f F) (hwF : Γ.wf F = true) (hc : Γ.Covers f.summary.closure) :
    Out W s env sm inits
      (fun W' v s' => v.Valid s' ∧ ValueHasType W' v (F.subst σ) ∧ FlowOK W' s' env Γ σ Φ)
      (run (makeClosure f env nm) s) := by
  obtain ⟨tps, recv, ps, rest, res, rfl⟩ : ∃ a r ps rest res, F = .fn a r ps rest res := by
    cases hf; exact ⟨_, _, _, _, _, rfl⟩
  have hFs : ∃ a r ps' rest' res', (Ty.fn tps recv ps rest res).subst σ = .fn a r ps' rest' res' :=
    ⟨_, _, _, _, _, Ty.subst_fn σ tps recv ps rest res⟩
  have hfp := ht.library.functionPrototype_lt
  have hop := ht.library.objectPrototype_lt
  obtain ⟨e, he⟩ := ht.env
  have henv := Logic.lt_of_env? he
  have hl := ht.store.objs_none
  rcases f with ⟨name, params, restPat, body, kind⟩
  rcases hkind with rfl | rfl
  · rw [Logic.run_makeClosure_normal]
    let o₁ := Logic.closureObj (.mk name params restPat body .normal) env nm
      s.intrinsics.functionPrototype (s.objs.size + 1)
    let o₂ := Logic.prototypeObj s.intrinsics.objectPrototype s.objs.size
    have hg : Grows s { s with objs := (s.objs.push o₁).push o₂ } :=
      (Grows.push s o₁).trans (Grows.push { s with objs := s.objs.push o₁ } o₂)
    have h₁ : Logic.ObjWF { s with objs := (s.objs.push o₁).push o₂ } s.objs.size o₁ := by
      refine ⟨fun p hp => ?_, fun kp hkp => ?_, ?_⟩
      · cases hp; exact hfp
      · simp only [o₁, Logic.closureObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
        rcases hkp with rfl | rfl | rfl <;> simp [Property.Valid, Value.Valid] <;> lomega
      · exact ⟨(by simpa using henv), fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
    have h₂ : Logic.ObjWF { s with objs := (s.objs.push o₁).push o₂ } (s.objs.size + 1) o₂ := by
      refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
      · cases hp; lomega
      · simp only [o₂, Logic.prototypeObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
        rcases hkp with rfl
        simp [Property.Valid, Value.Valid]; lomega
    have hcells := ht.store.cells.pushObj₂ h₁ h₂
    refine ⟨_, Step.alloc_closure (o := o₁) ht.store hg rfl hcells
      (by simp [o₁, State.obj?, Array.getElem?_push]) rfl hFs
      (closureHasType_new ht.store ht.flow ht.tvars ht.closed ht.wf hf hwF hc hg rfl rfl rfl) rfl hfrag ?_, ?_⟩
    · intro l o' c' ho' hk'
      simp only [State.obj?, Array.getElem?_push, Array.size_push] at ho'
      split at ho'
      · cases ho'; simp [Logic.prototypeObj] at hk'
      · split at ho'
        · cases ho'; simp only [Logic.closureObj, ObjKind.closure.injEq] at hk'; exact .inr hk'.symm
        · exact .inl ⟨o', ho', hk'⟩
    · exact ⟨by simp [Value.Valid] <;> lomega,
        ValueHasType.of_fn (d := .function ((Ty.fn tps recv ps rest res).subst σ))
          (by simp [StoreTy.withObj]) (sub_refl _) hFs, (hg.flowOK ht.flow).withObj hl⟩
  · rw [run_makeClosure_arrow]
    have hg : Grows s { s with objs := s.objs.push (arrowObj (.mk name params restPat body .arrow)
        env nm s.intrinsics.functionPrototype) } := Grows.push s _
    have hcells := ht.store.cells.pushObj
      (o := arrowObj (.mk name params restPat body .arrow) env nm s.intrinsics.functionPrototype)
      ⟨fun p hp => (by cases hp; exact hfp), fun kp hkp => (by
        simp only [arrowObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
        rcases hkp with rfl | rfl <;> simp [Property.Valid, Value.Valid]),
        ⟨henv, fun _ h => (by cases h), fun _ _ h => (by cases h)⟩⟩
    refine ⟨_, Step.alloc_closure
      (o := arrowObj (.mk name params restPat body .arrow) env nm s.intrinsics.functionPrototype)
      ht.store hg rfl hcells (by simp) rfl hFs
      (closureHasType_new ht.store ht.flow ht.tvars ht.closed ht.wf hf hwF hc hg rfl rfl rfl) rfl hfrag ?_, ?_⟩
    · intro l o' c' ho' hk'
      simp only [Logic.obj?_pushObj] at ho'
      split at ho'
      · cases ho'; simp only [arrowObj, ObjKind.closure.injEq] at hk'; exact .inr hk'.symm
      · exact .inl ⟨o', ho', hk'⟩
    · exact ⟨by simp [Value.Valid] <;> lomega,
        ValueHasType.of_fn (d := .function ((Ty.fn tps recv ps rest res).subst σ))
          (by simp [StoreTy.withObj]) (sub_refl _) hFs, (hg.flowOK ht.flow).withObj hl⟩

end make

end JS.Types

namespace JS.Types

open JS.Logic (run)

/-- An anonymous function literal of the fragment evaluates to a closure of its type. -/
theorem safe_function {k : Nat} {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx}
    {σ : List (String × Ty)} {Φ : Flow} {ps : List Pattern} {r : Option Pattern} {b : List Stmt}
    {kd : FunctionKind} {F : Ty} (hfrag : (Function.mk none ps r b kd).inFragment = true)
    (hkind : kd = .normal ∨ kd = .arrow) (hwF : Γ.wf F = true) (hf : HasFunction Γ (.mk none ps r b kd) F)
    (hc : Γ.Covers (Expr.function (.mk none ps r b kd)).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.function (.mk none ps r b kd)).summary []
      (ExprR env Γ σ F (some (Φ.capture (Function.mk none ps r b kd).summary.closure.inner))
        (some (Φ.capture (Function.mk none ps r b kd).summary.closure.inner)))
      (run (evalExpr (k + 1) env (.function (.mk none ps r b kd))) s) := by
  have heval : evalExpr (k + 1) env (.function (.mk none ps r b kd)) =
      makeClosure (.mk none ps r b kd) env (Function.nameOr (.mk none ps r b kd) (JSString.ofString "")) := by
    simp only [evalExpr, makeFunctionExpression]
  rw [heval]
  simp only [Expr.summary] at hc ⊢
  refine (makeClosure_out ht hfrag hkind hf hwF hc).mono (fun _ h => h) (fun h => h) (fun _ h => h)
    (fun W' v s' _ ⟨hv, hty, hfl⟩ => ⟨hv, hty, ?_⟩)
  simp only [ite_self]
  exact FlowOK.congr hfl rfl rfl

end JS.Types

namespace JS.Types

/-- Allocating an object typed with a storage type is a typed step. -/
theorem Step.alloc_storage {W : StoreTy} {s : State} {o : Obj} {d : ObjTy} {env : EnvLoc} {sm : Summary}
    {inits : List String} (hs : StoreOK W s) (hcells : Logic.CellsWF { s with objs := s.objs.push o })
    (hk : ∀ c, o.kind ≠ .closure c) (hd : d.storage = true)
    (hok : ObjOK (W.withObj s.objs.size d) { s with objs := s.objs.push o } o d) :
    Step W s (W.withObj s.objs.size d) { s with objs := s.objs.push o } env sm inits where
  ext := StoreTy.withObj_ext hs.objs_none
  ok := by
    have hl := hs.objs_none
    have hg := Grows.push s o
    refine ⟨fun l d' hd' => ?_, fun l bs hb => ?_, hcells, hs.imports_of_envs (StoreTy.withObj_ext hl) hg.envs hg.globalEnv⟩
    · simp only [StoreTy.withObj] at hd'
      split at hd'
      · rename_i he; subst he; cases hd'
        exact ⟨o, by simp, hok⟩
      · obtain ⟨o', ho', hok'⟩ := hs.objs l d' hd'
        exact ⟨o', hg.objs l o' ho', (hg.objOK hok').withObj hl⟩
    · obtain ⟨hnd, e, he, hv⟩ := hs.envs l bs hb
      refine ⟨hnd, e, by rw [hg.envs]; exact he, fun x t hm => ?_⟩
      obtain ⟨b, hb', hbv⟩ := hv x t hm
      exact ⟨b, hb', fun v hv' => ValueHasType.mono (StoreTy.withObj_ext hl) _ (hbv v hv')⟩
  preserves := (Grows.push s o).preserves W
  assigns := (Grows.push s o).assigns W env sm inits
  newObjs := fun l d' h h' => by
    simp only [StoreTy.withObj] at h
    split at h
    · rename_i he; subst he; cases h
      refine ⟨Nat.le_refl _, fun _ _ h => ?_⟩
      subst h; simp [ObjTy.storage] at hd
    · rw [h] at h'; cases h'
  newEnvs := fun _ _ h h' => by
    simp only [StoreTy.withObj] at h
    rw [h] at h'; cases h'
  closures := (ClosuresFrom.push s o hk).fragment

end JS.Types

namespace JS.Types

/-- A function literal has the type of its function, up to subtyping. -/
theorem HasType.function_inv {Γ : Ctx} {Φ : Fl} {e : Expr} {τ : Ty} {t f : Fl}
    (hd : HasType Γ Φ e τ t f) : ∀ g, e = .function g → ∀ Φ₀, Φ = some Φ₀ →
      ∃ F, (g.kind = .normal ∨ g.kind = .arrow) ∧ Γ.wf F = true ∧ HasFunction (Γ.withSelf g F) g F ∧
        sub F τ = true ∧ t = some (Φ₀.capture g.summary.closure.inner) ∧ f = t := by
  has_type_rec (fun Γ Φ e τ t f _ => ∀ g, e = .function g → ∀ Φ₀, Φ = some Φ₀ →
      ∃ F, (g.kind = .normal ∨ g.kind = .arrow) ∧ Γ.wf F = true ∧ HasFunction (Γ.withSelf g F) g F ∧
        sub F τ = true ∧ t = some (Φ₀.capture g.summary.closure.inner) ∧ f = t) using hd
  case dead => intro _ _ _ _ _ _ hΦ; cases hΦ
  case subsume =>
    intro _ _ _ s _ _ _ _ hsub ih g he Φ₀ hΦ
    obtain ⟨F, hk, hwF, hf, hF, ht, hft⟩ := ih g he Φ₀ hΦ
    exact ⟨F, hk, hwF, hf, sub_trans _ _ _ hF hsub, ht, hft⟩
  case function =>
    intro _ _ _ _ hk _ hwF hf _ g he Φ₀ hΦ
    cases he; cases hΦ
    exact ⟨_, hk.imp id (·.1), hwF, hf, sub_refl _, rfl, rfl⟩
  all_goals intros
  all_goals first
    | exact True.intro
    | (rename_i he _ _; cases he)

end JS.Types
