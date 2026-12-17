import JS.Types.Safety.Call

/-!
# Call expressions

A call of a function value: the callee, then the arguments, each of its parameter's type, then
the call, whose instantiated result type the value has. Afterwards only the facts calls preserve
hold.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

section args

variable {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc}

/-- What the arguments of a call evaluate to: values of the parameter types, and the facts
after them. -/
def ArgsR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (ps : List Ty) (rest : Option Ty)
    (Φa : Fl) : StoreTy → List (Option Value) → State → Prop :=
  fun W vals s => ∃ vs, vals = vs.map some ∧ ArgsHaveTypes W vs (ps.map (·.subst σ)) (rest.map (·.subst σ)) ∧
    (∀ v ∈ vs, v.Valid s) ∧ EnvMatches W s env Γ σ Φa

/-- Argument lists of expressions and spread arguments satisfying `P` are safe with each fuel up
to `n + 1`. -/
def ArgsSafe (P : Expr → Prop) (n : Nat) : Prop :=
  ∀ {Γ : Ctx} {σ : List (String × Ty)} {env : EnvLoc} (args : List ArrayElem) {m : Nat} {ps : List Ty}
    {rest : Option Ty} {Φ : Flow} {Φa : Fl} {W : StoreTy} {s : State}, m ≤ n + 1 →
    (∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) →
    HasArgs Γ (some Φ) args ps rest Φa → Γ.Covers (ArrayElem.summaries args) → Typed W s env Γ σ Φ →
    Out W s env (ArrayElem.summaries args) [] (ArgsR env Γ σ ps rest Φa) (run (evalElems m env args) s)

end args

/-- Instantiating a function type's parts at the type arguments and then closing them is closing
the parts under the binders and then instantiating at the closed type arguments. -/
theorem inst_subst {σ : List (String × Ty)} (hcl : Closed σ) {tps : List String} {targs : List Ty}
    (hlen : targs.length = tps.length) {t : Ty}
    (hhyg : ∀ u ∈ targs, ∀ a ∈ u.freeVars, a ∉ t.binders) :
    (t.subst (tps.zip targs)).subst σ = (t.subst (Ty.under σ tps)).subst (tps.zip (targs.map (·.subst σ))) := by
  have hzip : (tps.zip targs).map (fun p => (p.1, p.2.subst σ)) = tps.zip (targs.map (·.subst σ)) :=
    zip_map_snd _ tps targs
  rw [Ty.subst_subst_args hcl _ t (fun p hp a ha => hhyg p.2 (List.of_mem_zip hp).2 a ha), hzip,
    Ty.subst_subst (hcl.under tps)]
  apply Ty.subst_congr
  intro a _
  have hkeys : (tps.zip (targs.map (·.subst σ))).map (·.1) = tps :=
    List.map_fst_zip (by simp [hlen])
  rw [List.lookup_append, List.lookup_append, Ty.lookup_under]
  by_cases ha : a ∈ tps
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem' (hkeys ▸ ha))
    simp [ha, hu]
  · have : (tps.zip (targs.map (·.subst σ))).lookup a = none := lookup_none_of_keys hkeys ha
    simp [ha, this]

theorem Ty.subst_fn_ok {σ : List (String × Ty)} {tps : List String} {recv : Ty} {ps : List Ty}
    {rest : Option Ty} {res : Ty} :
    ∃ a r ps' rest' res', (Ty.fn tps recv ps rest res).subst σ = .fn a r ps' rest' res' :=
  ⟨_, _, _, _, _, Ty.subst_fn σ tps recv ps rest res⟩

theorem argsAvoid_hyg {recv : Ty} {ps : List Ty} {rest : Option Ty} {res : Ty} {targs : List Ty}
    (h : Ty.argsAvoid recv ps rest res targs = true) {t : Ty} (ht : t ∈ recv :: res :: ps ++ rest.toList) :
    ∀ u ∈ targs, ∀ a ∈ u.freeVars, a ∉ t.binders := by
  intro u hu a ha hb
  have := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u hu) a ha) t ht
  simp [hb] at this

section call

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State} {env : EnvLoc}

theorem evalExpr_call_ident {m : Nat} {x : String} {args : List ArrayElem} :
    evalExpr (m + 2) env (.call (.ident x) args) =
      (do let f ← evalExpr (m + 1) env (.ident x)
          let argv ← evalArgs (m + 1) env args
          let c ← isCallable f
          if c = true then callFunction (m + 1) f .undefined argv
          else do
            throwError .type "Value is not a function"
            callFunction (m + 1) f .undefined argv) := by
  simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]


/-- A callee whose reference is its value: not a variable or a property reference. -/
def _root_.JS.Expr.isValueRef : Expr → Bool
  | .ident _ | .member .. | .index .. | .superMember _ | .superIndex _ | .optionalChain .. => false
  | _ => true

/-- A call of a variable or of a value: the callee, then the arguments and the call with receiver
`undefined`. -/
theorem evalExpr_call_callee {m : Nat} {e : Expr} {args : List ArrayElem}
    (he : (∃ x, e = .ident x) ∨ e.isValueRef = true) :
    ∃ j ≤ m + 1, evalExpr (m + 2) env (.call e args) =
      (do let f ← evalExpr j env e
          let argv ← evalArgs (m + 1) env args
          let c ← isCallable f
          if c = true then callFunction (m + 1) f .undefined argv
          else do
            throwError .type "Value is not a function"
            callFunction (m + 1) f .undefined argv) := by
  rcases he with ⟨x, rfl⟩ | hv
  · exact ⟨m + 1, Nat.le_refl _, evalExpr_call_ident⟩
  · refine ⟨m, Nat.le_succ m, ?_⟩
    cases e <;> first
      | (simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]; done)
      | simp [Expr.isValueRef] at hv

/-- A call of a variable or of a value holding a function value. -/
theorem safe_call {P : Expr → Prop} {k : Nat} (ih : ∀ j ≤ k, ExprSafe P j)
    (hargs : ∀ n < k, ArgsSafe P n) (hcall : CallSafe k)
    {e : Expr} {args : List ArrayElem} (he : (∃ x, e = .ident x) ∨ e.isValueRef = true) (hPx : P e)
    (hP : ∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) {tps : List String} {recv : Ty} {ps : List Ty}
    {rest : Option Ty} {res : Ty} {ct cf Φa : Fl} {targs : List Ty}
    (hdf : HasType Γ (some Φ) e (.fn tps recv ps rest res) ct cf)
    (hlen : targs.length = tps.length) (hwf : targs.all Γ.wf = true)
    (hav : Ty.argsAvoid recv ps rest res targs = true)
    (hr : sub .undefined (recv.subst (tps.zip targs)) = true)
    (ha : HasArgs Γ (Fl.val ct cf) args (ps.map (·.subst (tps.zip targs)))
      (rest.map (·.subst (tps.zip targs))) Φa)
    (hc : Γ.Covers (Expr.call e args).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.call e args).summary []
      (ExprR env Γ σ (res.subst (tps.zip targs)) (Φa.map (·.afterCall Γ)) (Φa.map (·.afterCall Γ)))
      (run (evalExpr (k + 1) env (.call e args)) s) := by
  cases k with
  | zero => simp only [evalExpr, evalRef, run_bind, run_throw]; trivial
  | succ m =>
  obtain ⟨j, hj, heq⟩ := evalExpr_call_callee (env := env) (m := m) (args := args) he
  rw [heq]
  rw [show (Expr.call e args).summary =
    e.summary ++ ArrayElem.summaries args ++ { calls := true } by simp only [Expr.summary]] at hc ⊢
  refine Out.bind_into (sm₂ := ArrayElem.summaries args ++ { calls := true }) ht.store ht.env
    (ih j hj hPx hdf hc.left.left ht) (fun W₁ f s₁ hst ⟨hfv, hft, hff⟩ => ?_)
    (fun y hy => by simp only [Summary.append_assigned, List.mem_append, or_assoc] at hy ⊢; exact hy)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, or_assoc] at h ⊢; exact h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hff.val hst.ok).some_of
  rw [heq] at ha
  have ht₁ := ht.next hst hf₁
  simp only [evalArgs, bind_assoc]
  refine Out.bind_into (sm₂ := { calls := true }) ht₁.store ht₁.env
    (hargs m (by omega) args (m := m) (by omega) hP ha hc.left.right ht₁)
    (fun W₂ vals s₂ hst₂ ⟨vs, hvs, hargs, hvv, hfa⟩ => ?_)
    (fun y hy => by simp only [Summary.append_assigned, List.mem_append] at hy ⊢; exact hy)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢; exact h)
  subst hvs
  simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id', pure_bind]
  have hfv₂ : f.Valid s₂ := Value.Valid.mono hst₂.preserves.objs_size hfv
  obtain ⟨b, hb⟩ := run_isCallable (s := s₂) hfv₂
  rw [run_bind, hb]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [run_bind, run_throwError]
    have := Out.throwError (α := Unit) (env := env) (sm := { calls := true }) (inits := [])
      (R := fun _ _ _ => True) hst₂.ok (ht₁.library.step hst₂).toRealmOK .type "Value is not a function"
    rw [run_throwError] at this
    exact this
  | true =>
  simp only [↓reduceIte]
  have hσ := ht.tvars
  have hcl := ht.closed
  let σ' := tps.zip (targs.map (·.subst σ))
  have hσ' : σ'.map (·.1) = tps := List.map_fst_zip (by simp [hlen])
  have hcl' : Closed σ' := by
    intro p hp
    have hu := (List.of_mem_zip hp).2
    obtain ⟨u, hu', heq⟩ := List.mem_map.mp hu
    rw [← heq]
    exact Ty.subst_closed_of_wf hcl hσ (List.all_eq_true.mp hwf u hu')
  have hco := hcall (f := f) (F := (Ty.fn tps recv ps rest res).subst σ) (σ := σ') (thisV := .undefined)
    (args := vs) hst₂.ok (ht₁.library.step hst₂) (hst₂.closures ht₁.closures) (ValueHasType.mono hst₂.ext _ hft)
    (Ty.subst_fn σ tps recv ps rest res) hσ' hcl'
    (by
      rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))]
      exact ValueHasType.of_subtype (s := .undefined) rfl (by simpa using sub_subst σ _ _ hr))
    trivial
    (by
      have e1 : (ps.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
          (ps.map (·.subst (tps.zip targs))).map (·.subst σ) := by
        simp only [List.map_map]
        exact List.map_congr_left fun p hp => (inst_subst hcl hlen (argsAvoid_hyg hav (by simp [hp]))).symm
      have e2 : (rest.map (·.subst (Ty.under σ tps))).map (·.subst σ') =
          (rest.map (·.subst (tps.zip targs))).map (·.subst σ) := by
        cases rest with
        | none => rfl
        | some r =>
          simp only [Option.map_some, Option.some.injEq]
          exact (inst_subst hcl hlen (argsAvoid_hyg hav (by simp))).symm
      rw [e1, e2]; exact hargs)
    hvv
  rw [← inst_subst hcl hlen (argsAvoid_hyg hav (by simp))] at hco
  refine (hco.out (env := env) (sm := { calls := true }) (inits := []) rfl).mono (fun _ h => h) (fun h => h)
    (fun _ h => h) (fun W₃ v s₃ hst₃ ⟨hvt, hvv'⟩ => ⟨hvv', hvt, ?_⟩)
  obtain ⟨Φ₂, rfl, hf₂⟩ := hfa.some_of
  simp only [ite_self, Option.map_some]
  have hfr := hf₂.frame hst₂.ok hst₃.ext hst₃.ok hst₃.preserves hst₃.assigns hst₃.newEnvs
  exact FlowOK.congr hfr (by simp [Flow.weaken, Flow.forget_nil, Flow.capture])
    (by simp [Flow.weaken, Flow.forget_nil, Flow.capture])

end call

end JS.Types
