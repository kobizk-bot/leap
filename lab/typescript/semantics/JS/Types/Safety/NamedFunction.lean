import JS.Types.Safety.Instantiate

/-!
# Named function expressions

A named function expression binds its own name, immutably, in a record of its own between the
closure and the current environment. The store typing gains the record, typed with the
function's type, and the closure; the closure's code is typed in the context with the name.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- Facts depend on a context only through its bindings, which of them calls preserve, the
bindings closures assign and the type of `this`. -/
theorem FlowOK.ctx_eq {W : StoreTy} {s : State} {env : EnvLoc} {Γ Γ' : Ctx} {σ} {Φ : Flow}
    (hl : ∀ y, Γ'.lookup y = Γ.lookup y) (hs : ∀ y, Γ'.stable y = Γ.stable y)
    (hc : Γ'.closureWritten = Γ.closureWritten) (ht : Γ'.this = Γ.this)
    (h : FlowOK W s env Γ σ Φ) : FlowOK W s env Γ' σ Φ := by
  have hty : ∀ x, Φ.typeOf Γ' x = Φ.typeOf Γ x := fun x => by simp [Flow.typeOf, hl]
  refine ⟨fun x vt hx => ?_, fun y l bs t hr hw hm => by rw [hl]; exact h.scope y l bs t hr hw hm,
    fun x t hx => by rw [hl]; exact h.types x t hx, fun i a hi => ?_, by rw [ht]; exact h.this⟩
  · rw [hl] at hx
    obtain ⟨l, b, bs, hb, hw, hm, hmut, hval, hst, hsh⟩ := h.vars x vt hx
    exact ⟨l, b, bs, hb, hw, hm, hmut, fun v hv t ht' => hval v hv t (by rw [← hty]; exact ht'),
      fun h' => hst (by rw [← hs]; exact h'), fun h1 h2 => hsh h1 (by rw [← hc]; exact h2)⟩
  · obtain ⟨ha, hgi, rest⟩ := h.bounds i a hi
    exact ⟨by rw [hl]; exact ha, fun y hy => by rw [hl]; exact hgi y hy, rest⟩

/-- The context of a named function's code is its context extended with the name. -/
theorem withSelf_lookup {Γ : Ctx} {x : String} {ps : List Pattern} {r : Option Pattern}
    {b : List Stmt} {F : Ty} (y : String) :
    (Γ.withSelf (.mk (some x) ps r b .normal) F).lookup y = (Γ.extend [(x, ⟨F, false⟩)]).lookup y := by
  simp [Ctx.withSelf, Ctx.extend, Ctx.lookup]

theorem withSelf_stable {Γ : Ctx} {x : String} {ps : List Pattern} {r : Option Pattern}
    {b : List Stmt} {F : Ty} (y : String) :
    (Γ.withSelf (.mk (some x) ps r b .normal) F).stable y = (Γ.extend [(x, ⟨F, false⟩)]).stable y := by
  unfold Ctx.stable
  rw [withSelf_lookup]
  by_cases hy : y = x
  · subst hy; simp [Ctx.extend, Ctx.lookup]
  · cases h : (Γ.extend [(x, ⟨F, false⟩)]).lookup y with
    | none => rfl
    | some vt => simp [Ctx.withSelf, Ctx.extend, hy]

/-- The record a named function expression creates. -/
def selfRec (env : EnvLoc) (x : String) (l : Loc) : EnvRec :=
  { outer := some env, vars := [(x, ⟨some (.object l), false⟩)] }

/-- The state after a named function expression. -/
def selfState (s : State) (env : EnvLoc) (x : String) (f : Function) : State :=
  { s with
    envs := s.envs.push (selfRec env x s.objs.size),
    objs := (s.objs.push (Logic.closureObj f s.envs.size (ofString x) s.intrinsics.functionPrototype
      (s.objs.size + 1))).push (Logic.prototypeObj s.intrinsics.objectPrototype s.objs.size) }

theorem run_namedFunction {k : Nat} {env : EnvLoc} {s : State} {x : String} {ps : List Pattern}
    {r : Option Pattern} {b : List Stmt} :
    run (evalExpr (k + 1) env (.function (.mk (some x) ps r b .normal))) s =
      (.ok (.object s.objs.size), selfState s env x (.mk (some x) ps r b .normal)) := by
  simp only [evalExpr, makeFunctionExpression]
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  have h0 : ({ s with envs := s.envs.push { outer := some env } } : State).env? s.envs.size =
      some { outer := some env } := by simp
  rw [run_bind, Logic.run_declare h0 rfl]
  dsimp only
  rw [run_bind, Logic.run_makeClosure_normal]
  dsimp only
  rw [run_bind, Logic.run_initializeBinding (r := { vars := [] ++ [(x, ⟨none, false⟩)], outer := some env })
    (b := ⟨none, false⟩)
    (by simp [State.env?, Array.set!_eq_setIfInBounds]) (by simp)]
  dsimp only
  rw [run_pure]
  simp only [selfState, selfRec, Logic.writeBinding, Array.set!_eq_setIfInBounds,
    Array.setIfInBounds_setIfInBounds]
  rw [← Array.set!_eq_setIfInBounds, push_set_size]
  simp [Logic.updateVars]


section state

variable {s : State} {env : EnvLoc} {x : String} {f : Function}

theorem selfState_obj?_old {l : Loc} (hl : l < s.objs.size) : (selfState s env x f).obj? l = s.obj? l := by
  simp [selfState, State.obj?, Array.getElem?_push, Nat.ne_of_lt hl, show l ≠ s.objs.size + 1 by lomega]

theorem selfState_obj?_closure : (selfState s env x f).obj? s.objs.size =
    some (Logic.closureObj f s.envs.size (ofString x) s.intrinsics.functionPrototype (s.objs.size + 1)) := by
  simp [selfState, State.obj?, Array.getElem?_push]

theorem selfState_obj?_proto : (selfState s env x f).obj? (s.objs.size + 1) =
    some (Logic.prototypeObj s.intrinsics.objectPrototype s.objs.size) := by
  simp only [selfState, State.obj?]
  rw [Array.getElem?_push]
  simp

theorem selfState_env?_old {l : EnvLoc} (hl : l < s.envs.size) : (selfState s env x f).env? l = s.env? l := by
  simp [selfState, State.env?, Array.getElem?_push, Nat.ne_of_lt hl]

theorem selfState_env?_new : (selfState s env x f).env? s.envs.size = some (selfRec env x s.objs.size) := by
  simp [selfState, State.env?]

theorem selfState_grows : Grows (s.pushEnv (selfRec env x s.objs.size)) (selfState s env x f) :=
  (Grows.push _ _).trans (Grows.push _ _)

theorem selfState_cells (hc : Logic.CellsWF s) (henv : env < s.envs.size)
    (hfp : s.intrinsics.functionPrototype < s.objs.size) (hop : s.intrinsics.objectPrototype < s.objs.size) :
    Logic.CellsWF (selfState s env x f) := by
  have hsz : (selfState s env x f).objs.size = s.objs.size + 2 := by simp [selfState]
  have hes : (selfState s env x f).envs.size = s.envs.size + 1 := by simp [selfState]
  have hle : s.objs.size ≤ (selfState s env x f).objs.size := by rw [hsz]; omega
  have hle' : s.envs.size ≤ (selfState s env x f).envs.size := by rw [hes]; omega
  constructor
  · intro l o ho
    by_cases hl : l < s.objs.size
    · rw [selfState_obj?_old hl] at ho
      exact (hc.objs l o ho).mono hle hle'
    · by_cases hl' : l = s.objs.size
      · subst hl'
        rw [selfState_obj?_closure] at ho
        cases ho
        refine ⟨fun p hp => ?_, fun kp hkp => ?_, ?_⟩
        · cases hp; exact hfp
        · simp only [Logic.closureObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          rcases hkp with rfl | rfl | rfl <;> simp [Property.Valid, Value.Valid] <;> rw [hsz] <;> lomega
        · simp [Logic.closureObj, Logic.KindWF, Logic.ClosureWF, hes]
      · have hl'' : l = s.objs.size + 1 := by
          have := Logic.lt_of_obj? ho; rw [hsz] at this; lomega
        subst hl''
        rw [selfState_obj?_proto] at ho
        cases ho
        refine ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
        · cases hp; lomega
        · simp only [Logic.prototypeObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
          subst hkp
          simp [Property.Valid, Value.Valid]; rw [hsz]; lomega
  · intro e r he
    by_cases hl : e < s.envs.size
    · rw [selfState_env?_old hl] at he
      exact (hc.envs e r he).mono hle
    · have he' : e = s.envs.size := by
        have := Logic.lt_of_env? he; rw [hes] at this; lomega
      subst he'
      rw [selfState_env?_new] at he
      cases he
      refine ⟨fun o ho => by cases ho; exact henv, fun xb hxb v hv => ?_, fun _ h => by cases h⟩
      simp only [selfRec, List.mem_singleton] at hxb
      subst hxb
      cases hv
      simp only [Value.Valid]; rw [hsz]; lomega

end state

/-- A named function expression of the fragment evaluates to a closure of its type. -/
theorem safe_named_function {k : Nat} {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx}
    {σ : List (String × Ty)} {Φ : Flow} {x : String} {ps : List Pattern} {r : Option Pattern}
    {b : List Stmt} {F : Ty} (hfrag : (Function.mk (some x) ps r b .normal).inFragment = true)
    (hfresh : Γ.fresh [x] = true) (hwF : Γ.wf F = true)
    (hf : HasFunction (Γ.withSelf (.mk (some x) ps r b .normal) F) (.mk (some x) ps r b .normal) F)
    (hc : Γ.Covers (Expr.function (.mk (some x) ps r b .normal)).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.function (.mk (some x) ps r b .normal)).summary []
      (ExprR env Γ σ F (some (Φ.capture (Function.mk (some x) ps r b .normal).summary.closure.inner))
        (some (Φ.capture (Function.mk (some x) ps r b .normal).summary.closure.inner)))
      (run (evalExpr (k + 1) env (.function (.mk (some x) ps r b .normal))) s) := by
  rw [run_namedFunction]
  simp only [Expr.summary] at hc ⊢
  have hs := ht.store
  obtain ⟨e₀, he₀⟩ := ht.env
  have hdecls : ([(x, ⟨F, false⟩)] : List (String × VarTy)).map (·.1) = [x] := rfl
  have hfresh' : Γ.fresh (([(x, ⟨F, false⟩)] : List (String × VarTy)).map (·.1)) = true := hfresh
  have hgrow : Grows (s.pushEnv (selfRec env x s.objs.size))
      (selfState s env x (.mk (some x) ps r b .normal)) := selfState_grows
  have hfree : (W.withEnv s.envs.size (blockTy σ [(x, ⟨F, false⟩)])
      (blockShared Γ [(x, ⟨F, false⟩)])).objs s.objs.size = none := hs.objs_none
  have hext₁ := hs.withEnv_ext (blockTy σ [(x, ⟨F, false⟩)]) (blockShared Γ [(x, ⟨F, false⟩)])
  have hext := hext₁.trans (StoreTy.withObj_ext (d := .function (F.subst σ)) hfree)
  obtain ⟨a, rc, ps', rest, res, hF⟩ : ∃ a r ps rest res, F = .fn a r ps rest res := by
    generalize Γ.withSelf (.mk (some x) ps r b .normal) F = G at hf
    generalize Function.mk (some x) ps r b .normal = g at hf
    generalize hT : F = T at hf
    cases hf; exact ⟨_, _, _, _, _, rfl⟩
  have hval : ValueHasType ((W.withEnv s.envs.size (blockTy σ [(x, ⟨F, false⟩)])
      (blockShared Γ [(x, ⟨F, false⟩)])).withObj s.objs.size (.function (F.subst σ)))
      (.object s.objs.size) (F.subst σ) :=
    ValueHasType.of_fn (d := .function (F.subst σ)) (by simp [StoreTy.withObj]) (sub_refl _)
      ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
  have h₂ := (hgrow.flowOK (FlowOK.pushEnv (r := selfRec env x s.objs.size) hs ht.flow)).withObj
    (d := .function (F.subst σ)) hfree
  have hn := selfState_env?_new (s := s) (env := env) (x := x) (f := .mk (some x) ps r b .normal)
  have hflowN := FlowOK.enter_rec (env := env) (Φ := Φ) (Ψ := Φ) (decls := [(x, ⟨F, false⟩)]) hfresh'
    h₂.vars h₂.scope h₂.types h₂.bounds hn rfl rfl rfl
    (fun y hy _ => by
      have : y ≠ x := by rintro rfl; simp at hy
      simp [selfRec, this])
    (fun y vt hy => by
      have hyx : y = x := by
        by_cases h : y = x
        · exact h
        · simp [List.lookup, beq_eq_false_iff_ne.mpr h] at hy
      subst hyx
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hy
      subst hy
      exact ⟨⟨some (.object s.objs.size), false⟩, by simp [selfRec], fun h => by simp at h,
        fun v hv => by cases hv; exact hval⟩)
    (by simp [StoreTy.withObj, StoreTy.withEnv]) (by simp [StoreTy.withObj, StoreTy.withEnv]) rfl rfl
    (by
      obtain ⟨v, hv, hvt⟩ := h₂.this
      exact ⟨v, .outer hn rfl rfl hv, hvt⟩)
  have hflowSelf := FlowOK.ctx_eq (Γ' := Γ.withSelf (.mk (some x) ps r b .normal) F) withSelf_lookup
    withSelf_stable rfl rfl hflowN
  let W' := (W.withEnv s.envs.size (blockTy σ [(x, ⟨F, false⟩)])
    (blockShared Γ [(x, ⟨F, false⟩)])).withObj s.objs.size (.function (F.subst σ))
  have henvs : ∀ l bs, W'.envs l = some bs → (bs.map (·.1)).Nodup ∧
      ∃ e, (selfState s env x (.mk (some x) ps r b .normal)).env? l = some e ∧
        ∀ y t, (y, t) ∈ bs → ∃ b, e.vars.lookup y = some b ∧ ∀ v, b.value = some v → ValueHasType W' v t := by
    intro l bs h
    simp only [W', StoreTy.withObj, StoreTy.withEnv] at h
    split at h
    · rename_i hl
      subst hl
      cases h
      refine ⟨by simp [blockTy], _, hn, fun y t hm => ?_⟩
      simp only [blockTy, List.map_cons, List.map_nil, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨⟨some (.object s.objs.size), false⟩, by simp [selfRec], fun v hv => by cases hv; exact hval⟩
    · obtain ⟨hnd', e, he, hv⟩ := hs.envs l bs h
      refine ⟨hnd', e, by rw [selfState_env?_old (Logic.lt_of_env? he)]; exact he, fun y t hm => ?_⟩
      obtain ⟨b', hb, hvb⟩ := hv y t hm
      exact ⟨b', hb, fun v h => ValueHasType.mono hext _ (hvb v h)⟩
  have himports := hs.imports_new hext (fun _ h => selfState_env?_old h) rfl (fun l bs h h' => by
    simp only [StoreTy.withObj, StoreTy.withEnv] at h
    split at h
    · rename_i hl
      subst hl
      exact ⟨_, hn, rfl⟩
    · rw [h] at h'; cases h')
  have hentry := FlowOK.entry_of henvs himports hflowSelf
  have hWF : (Γ.withSelf (.mk (some x) ps r b .normal) F).WF := by
    have h := ht.wf.extend (decls := [(x, ⟨F, false⟩)]) (by simp [hwF]) (fresh_arguments hfresh')
    refine ⟨fun y vt hy => ?_, ?_, ?_⟩
    · rw [withSelf_lookup] at hy
      simpa [Ctx.wf, Ctx.extend, Ctx.withSelf] using h.1 y vt hy
    · simpa [Ctx.wf, Ctx.extend, Ctx.withSelf] using h.2.1
    · rw [withSelf_lookup]; exact h.2.2
  have hct : ClosureHasType W' (selfState s env x (.mk (some x) ps r b .normal))
      { code := .function (.mk (some x) ps r b .normal), env := s.envs.size, kind := .normal,
        homeObject := none } (F.subst σ) := by
    refine ⟨.mk (some x) ps r b .normal, Γ.withSelf (.mk (some x) ps r b .normal) F, F, σ, rfl, rfl, hf,
      hWF, by simpa [Ctx.wf, Ctx.withSelf] using hwF, rfl, ht.tvars, ht.closed, hentry, ?_⟩
    intro y hy l bs t hr hw hm
    obtain ⟨vt', hvt'⟩ := Option.isSome_iff_exists.mp (hflowSelf.scope y l bs t hr hw hm)
    have hmut : vt'.mutable = true := by
      generalize Γ.withSelf (.mk (some x) ps r b .normal) F = G at hf hvt'
      generalize hg : Function.mk (some x) ps r b .normal = g at hf hy
      cases hf with
      | mk _ _ _ _ _ _ _ _ _ _ _ _ _ ha =>
        have := List.all_eq_true.mp ha y hy
        simpa [hvt'] using this
    obtain ⟨l', b', bs', hb', _, _, _, _, _, hsh⟩ := hflowSelf.vars y vt' hvt'
    rw [Resolves.unique hr hb'.1]
    exact hsh hmut (hc y hy)
  have hstore : StoreOK W' (selfState s env x (.mk (some x) ps r b .normal)) := by
    refine ⟨fun l d hd => ?_, henvs, selfState_cells hs.cells (Logic.lt_of_env? he₀)
      ht.library.functionPrototype_lt ht.library.objectPrototype_lt, himports⟩
    simp only [W', StoreTy.withObj] at hd
    split at hd
    · rename_i hl
      subst hl
      cases hd
      refine ⟨_, selfState_obj?_closure, ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩, ?_⟩
      exact hct
    · obtain ⟨o, ho, hok⟩ := hs.objs l d hd
      exact ⟨o, by rw [selfState_obj?_old (Logic.lt_of_obj? ho)]; exact ho,
        (hgrow.objOK (hok.pushEnv hs)).withObj hfree⟩
  refine ⟨W', ⟨hext, hstore, ?_, ?_, ?_, ?_, ?_⟩, by simp [Value.Valid, selfState]; lomega, hval, ?_⟩
  · refine ⟨by simp [selfState]; omega, by simp [selfState], fun l e he => ?_,
      fun l o ho => .inr (by rw [selfState_obj?_old (Logic.lt_of_obj? ho)]; exact ho), fun l len w h => ?_,
      rfl, rfl, fun l e e' h h' => by rw [selfState_env?_old (Logic.lt_of_env? h), h] at h'; cases h'; rfl, rfl⟩
    · exact ⟨e, by rw [selfState_env?_old (Logic.lt_of_env? he)]; exact he, rfl, rfl, rfl, fun _ => rfl,
        fun _ b hb hi => ⟨b, hb, hi⟩⟩
    · cases hlo : s.obj? l with
      | none => rw [hlo] at h; cases h
      | some o =>
        rw [hlo] at h
        exact ⟨len, w, by rw [selfState_obj?_old (Logic.lt_of_obj? hlo), hlo]; exact h, Nat.le_refl _⟩
  · intro l bs y t e e' _ _ he he'
    rw [selfState_env?_old (Logic.lt_of_env? he), he] at he'
    cases he'
    exact .inl rfl
  · intro l d h h'
    simp only [W', StoreTy.withObj] at h
    split at h
    · rename_i hl; subst hl; cases h
      exact ⟨Nat.le_refl _, fun _ _ h => by cases h⟩
    · simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
  · intro l bs h h'
    simp only [W', StoreTy.withObj, StoreTy.withEnv] at h
    split at h
    · rename_i hl; rw [hl]; exact Nat.le_refl _
    · rw [h] at h'; cases h'
  · intro hfc l o c ho hk
    by_cases hl : l < s.objs.size
    · rw [selfState_obj?_old hl] at ho
      exact hfc l o c ho hk
    · by_cases hl' : l = s.objs.size
      · subst hl'
        rw [selfState_obj?_closure] at ho
        cases ho
        simp only [Logic.closureObj, ObjKind.closure.injEq] at hk
        subst hk
        exact ⟨_, rfl, hfrag⟩
      · have hl'' : l = s.objs.size + 1 := by
          have := Logic.lt_of_obj? ho; simp [selfState] at this; lomega
        subst hl''
        rw [selfState_obj?_proto] at ho
        cases ho
        simp [Logic.prototypeObj] at hk
  · simp only [ite_self]
    exact FlowOK.congr (hgrow.flowOK (FlowOK.pushEnv hs ht.flow) |>.withObj hfree) rfl rfl

end JS.Types
