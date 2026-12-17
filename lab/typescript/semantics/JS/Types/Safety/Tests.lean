import JS.Types.Safety.Props

/-!
# Tests

The tests that narrow or bound: strict equality of a variable with a literal, of `typeof` of a
variable with a string, and of a discriminant field with a literal; and comparisons of an index
with an array's length. Their operands are variables, literals and lengths, whose evaluation
reads without effects.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

theorem evalExpr_ident {k : Nat} {env : EnvLoc} {x : String} :
    evalExpr (k + 1) env (.ident x) = getBinding env x := by
  simp only [evalExpr]

theorem run_evalExpr_zero {env : EnvLoc} {e : Expr} {s : State} :
    run (evalExpr 0 env e) s = (.error .outOfFuel, s) := by
  simp [evalExpr, run_throw]

/-- A strict equality operator's result. -/
theorem run_binaryOp_eq {call : CallFn} {op : BinaryOp} {eq : Bool} (hop : eqSense op = some eq)
    {x y : Value} {s : State} :
    run (binaryOp call op x y) s = (.ok (.bool (isStrictlyEqual x y == eq)), s) := by
  cases op <;> simp [eqSense] at hop <;> subst hop <;> simp [binaryOp, run_pure] <;> rfl

/-- A literal evaluates to a value whose strict equality is that of its singleton type's
value. -/
theorem lit_eval {l : Expr} {u : Ty} (h : litExprTy l = some u) :
    ∃ w w', (∀ k env s, run (evalExpr (k + 1) env l) s = (.ok w, s)) ∧ SingletonValue u w' ∧
      ∀ v, isStrictlyEqual v w = isStrictlyEqual v w' := by
  cases l with
  | num n =>
    obtain ⟨w', hw', he⟩ := litExprTy_number_test h
    exact ⟨.number n, w', fun _ _ _ => by simp [evalExpr, run_pure], hw', he⟩
  | str str =>
    simp only [litExprTy, Option.some.injEq] at h; subst h
    exact ⟨.string str, .string str, fun _ _ _ => rfl, rfl, fun _ => rfl⟩
  | bool b =>
    simp only [litExprTy, Option.some.injEq] at h; subst h
    exact ⟨.bool b, .bool b, fun _ _ _ => rfl, rfl, fun _ => rfl⟩
  | null =>
    simp only [litExprTy, Option.some.injEq] at h; subst h
    exact ⟨.null, .null, fun _ _ _ => rfl, rfl, fun _ => rfl⟩
  | undefined =>
    simp only [litExprTy, Option.some.injEq] at h; subst h
    exact ⟨.undefined, .undefined, fun _ _ _ => rfl, rfl, fun _ => rfl⟩
  | _ => simp [litExprTy] at h

section cases

variable {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State}
  {env : EnvLoc}

/-- Reading a variable that throws in its temporal dead zone. -/
theorem Out.tdz {α : Type} {R : StoreTy → α → State → Prop} {sm : Summary} {x : String}
    {l : EnvLoc} {b : Binding} {bs : List (String × Ty)} {d : Value → M α} (ht : Typed W s env Γ σ Φ)
    (hb : BindingAt s env x l b) (hl : W.envs l = some bs) (hv : bindingValue s l x b = none) :
    Out W s env sm [] R (run (getBinding env x >>= d) s) := by
  rw [run_bind, run_getBinding_none ht.store hb hl hv, run_throwError]
  exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env sm [], by simp [Value.Valid]⟩

theorem safe_eqLit {op : BinaryOp} {eq : Bool} {x : String} {vt : VarTy} {τ u : Ty} {l : Expr}
    (hop : eqSense op = some eq) (hx : Γ.lookup x = some vt) (hτ : Φ.typeOf Γ x = some τ)
    (hl : litExprTy l = some u) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op (.ident x) l).summary []
      (ExprR env Γ σ .boolean (Φ.refine x (τ.narrowEq u eq)) (Φ.refine x (τ.narrowEq u !eq)))
      (run (evalExpr (k + 1) env (.binary op (.ident x) l)) s) := by
  have hne : op ≠ .instanceof ∧ op ≠ .in := by
    constructor <;> rintro rfl <;> simp [eqSense] at hop
  rw [Operators.evalExpr_binary hne.1 hne.2]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    obtain ⟨lb, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
    rw [evalExpr_ident]
    cases hv : bindingValue s lb x b with
    | none => exact Out.tdz ht hb hbs hv
    | some v =>
      obtain ⟨w, w', hw, hw', he⟩ := lit_eval hl
      rw [run_bind, run_getBinding_some ht.store hb hv]
      dsimp only
      rw [run_bind, hw]
      dsimp only
      rw [run_binaryOp_eq hop]
      refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
      have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
      rw [he]
      cases heq : isStrictlyEqual v w' <;> cases eq <;>
        simp only [toBoolean, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true,
          Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
        exact hf.narrowEq hx hτ hb hv hw' heq

/-- A loose equality with `null` or `undefined` tests for both. -/
theorem run_binaryOp_loose {call : CallFn} {op : BinaryOp} {eq : Bool} (hop : looseSense op = some eq)
    {v w : Value} (hw : w = .null ∨ w = .undefined) {s : State} :
    run (binaryOp call op v w) s =
      (.ok (.bool ((isStrictlyEqual v .null || isStrictlyEqual v .undefined) == eq)), s) := by
  cases op <;> simp [looseSense] at hop <;> subst hop <;>
    rcases hw with rfl | rfl <;> cases v <;> rfl

theorem nullishLit_eval {l : Expr} (h : isNullishLit l = true) :
    ∃ w, (∀ k env s, run (evalExpr (k + 1) env l) s = (.ok w, s)) ∧ (w = .null ∨ w = .undefined) := by
  cases l <;> simp [isNullishLit] at h
  · exact ⟨.null, fun _ _ _ => rfl, .inl rfl⟩
  · exact ⟨.undefined, fun _ _ _ => rfl, .inr rfl⟩

theorem safe_eqNullish {op : BinaryOp} {eq : Bool} {x : String} {vt : VarTy} {τ : Ty} {l : Expr}
    (hop : looseSense op = some eq) (hx : Γ.lookup x = some vt) (hτ : Φ.typeOf Γ x = some τ)
    (hl : isNullishLit l = true) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op (.ident x) l).summary []
      (ExprR env Γ σ .boolean (Φ.refine x (τ.narrowNullish eq)) (Φ.refine x (τ.narrowNullish !eq)))
      (run (evalExpr (k + 1) env (.binary op (.ident x) l)) s) := by
  have hne : op ≠ .instanceof ∧ op ≠ .in := by
    constructor <;> rintro rfl <;> simp [looseSense] at hop
  rw [Operators.evalExpr_binary hne.1 hne.2]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    obtain ⟨lb, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
    rw [evalExpr_ident]
    cases hv : bindingValue s lb x b with
    | none => exact Out.tdz ht hb hbs hv
    | some v =>
      obtain ⟨w, hw, hwn⟩ := nullishLit_eval hl
      rw [run_bind, run_getBinding_some ht.store hb hv]
      dsimp only
      rw [run_bind, hw]
      dsimp only
      rw [run_binaryOp_loose hop hwn]
      refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
      have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
      cases heq : (isStrictlyEqual v .null || isStrictlyEqual v .undefined) <;> cases eq <;>
        simp only [toBoolean, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true,
          Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
        exact hf.narrowNullish hx hτ hb hv heq

theorem evalExpr_unary {op : UnaryOp} {e : Expr} :
    evalExpr (k + 1) env (.unary op e) = (do unaryOp (callFunction k) op (← evalExpr k env e)) := by
  simp only [evalExpr]

theorem run_typeOf {v : Value} (hv : v.Valid s) :
    ∃ actual : String, run (typeOf v) s = (.ok (ofString actual), s) := by
  obtain ⟨b, hb⟩ := run_isCallable (s := s) hv
  exact ⟨_, by simp only [typeOf, run_bind, hb]; rfl⟩

theorem safe_eqTypeof {op : BinaryOp} {eq : Bool} {x : String} {vt : VarTy} {τ : Ty}
    {tag : JSString} (hop : eqSense op = some eq) (hx : Γ.lookup x = some vt)
    (hτ : Φ.typeOf Γ x = some τ) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op (.unary .typeof (.ident x)) (.str tag)).summary []
      (ExprR env Γ σ .boolean (Φ.refine x (τ.narrowTypeof tag.toString eq))
        (Φ.refine x (τ.narrowTypeof tag.toString !eq)))
      (run (evalExpr (k + 1) env (.binary op (.unary .typeof (.ident x)) (.str tag))) s) := by
  have hne : op ≠ .instanceof ∧ op ≠ .in := by
    constructor <;> rintro rfl <;> simp [eqSense] at hop
  rw [Operators.evalExpr_binary hne.1 hne.2]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [evalExpr_unary]
    cases k with
    | zero => rw [run_bind, run_bind, run_evalExpr_zero]; trivial
    | succ k =>
      obtain ⟨lb, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
      rw [evalExpr_ident]
      cases hv : bindingValue s lb x b with
      | none =>
        rw [run_bind, run_bind, run_getBinding_none ht.store hb hbs hv, run_throwError]
        exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env _ [], by simp [Value.Valid]⟩
      | some v =>
        obtain ⟨actual, hr⟩ := run_typeOf (hb.valid ht.store hv)
        rw [run_bind, run_bind, run_getBinding_some ht.store hb hv]
        dsimp only
        simp only [unaryOp, run_bind, hr, run_pure]
        rw [show evalExpr (k + 1 + 1) env (.str tag) = pure (.string tag) by simp only [evalExpr],
          run_pure]
        dsimp only
        rw [run_binaryOp_eq hop]
        refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
        have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
        cases heq : isStrictlyEqual (.string (ofString actual)) (.string tag) <;> cases eq <;>
          simp only [toBoolean, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true,
            Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
          exact hf.narrowTypeof_test ht.store hx hτ hb hv hr heq

/-- A field read of a value of a type that has the field: the value found, as a field read. -/
theorem record_field_value {call : CallFn} {v : Value} {τ ft : Ty} {name : String}
    (hs : StoreOK W s) (hv : ValueHasType W v (τ.subst σ)) (hrf : τ.readField name = some ft) :
    ∃ fv, run (getMember call v (.string (ofString name))) s = (.ok fv, s) ∧ fv.Valid s ∧
      ∀ loc o, v = .object loc → s.obj? loc = some o → FieldRead s (PropertyKey.ofString name) o fv := by
  unfold Ty.readField at hrf
  dsimp only at hrf
  split at hrf
  · cases hrf
  obtain ⟨xs, hxs, _⟩ := Option.map_eq_some_iff.mp hrf
  obtain ⟨m, hmem, hvm⟩ := (ValueHasType.subst_members_iff W v σ τ).mp hv
  obtain ⟨y, hy, _⟩ := List.mapM_option_mem hxs m hmem
  obtain ⟨⟨mode, ft'⟩, hfield, _⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨loc, o, r, rfl, ho, hr, hr'⟩ := hvm.record_finds hs hfield
  rw [run_getMember_object hs hr]
  rcases hr' with rfl | ⟨v', w, e, c, rfl⟩
  · refine ⟨_, run_propertyValue_none, trivial, fun loc' o' he ho' => ?_⟩
    cases Value.object.inj he; cases Option.some.inj (ho.symm.trans ho')
    exact (hr.fieldRead ho).2 rfl
  · refine ⟨_, run_propertyValue_data, hr.valid hs.cells rfl, fun loc' o' he ho' => ?_⟩
    cases Value.object.inj he; cases Option.some.inj (ho.symm.trans ho')
    exact (hr.fieldRead ho).1 v' w e c rfl

theorem evalExpr_member {o : Expr} {name : String} :
    evalExpr (k + 1) env (.member o name) =
      (do let b ← evalExpr k env o; getMember (callFunction k) b (.string (ofString name))) := by
  simp only [evalExpr]

theorem safe_eqField {op : BinaryOp} {eq : Bool} {x : String} {vt : VarTy} {τ ft u : Ty}
    {fname : String} {l : Expr} (hop : eqSense op = some eq) (hx : Γ.lookup x = some vt)
    (hτ : Φ.typeOf Γ x = some τ) (hrf : τ.readField fname = some ft) (hl : litExprTy l = some u)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.binary op (.member (.ident x) fname) l).summary []
      (ExprR env Γ σ .boolean (Φ.refine x (τ.narrowField fname u eq))
        (Φ.refine x (τ.narrowField fname u !eq)))
      (run (evalExpr (k + 1) env (.binary op (.member (.ident x) fname) l)) s) := by
  have hne : op ≠ .instanceof ∧ op ≠ .in := by
    constructor <;> rintro rfl <;> simp [eqSense] at hop
  rw [Operators.evalExpr_binary hne.1 hne.2]
  cases k with
  | zero => rw [run_bind, run_evalExpr_zero]; trivial
  | succ k =>
    rw [evalExpr_member]
    cases k with
    | zero => rw [run_bind, run_bind, run_evalExpr_zero]; trivial
    | succ k =>
      obtain ⟨lb, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
      rw [evalExpr_ident]
      cases hv : bindingValue s lb x b with
      | none =>
        rw [run_bind, run_bind, run_getBinding_none ht.store hb hbs hv, run_throwError]
        exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env _ [], by simp [Value.Valid]⟩
      | some v =>
        have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
        obtain ⟨fv, hfv, _, hread⟩ := record_field_value (call := callFunction (k + 1)) ht.store
          (hf.current_value hx hτ hb hv) hrf
        obtain ⟨w, w', hw, hw', he⟩ := lit_eval hl
        rw [run_bind, run_bind, run_getBinding_some ht.store hb hv]
        dsimp only
        rw [hfv]
        dsimp only
        rw [run_bind, hw]
        dsimp only
        rw [run_binaryOp_eq hop]
        refine ⟨W, Step.refl ht.store env _ [], trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
        rw [he]
        cases heq : isStrictlyEqual fv w' <;> cases eq <;>
          simp only [toBoolean, beq_self_eq_true, Bool.false_beq, Bool.true_beq, Bool.not_true,
            Bool.not_false, ↓reduceIte, Bool.false_eq_true] <;>
          exact hf.narrowField_test ht.store hx hτ hb hv hw' hread heq

end cases

end JS.Types
