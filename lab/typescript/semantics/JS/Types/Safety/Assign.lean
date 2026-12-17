import JS.Types.Safety.Bindings

/-!
# Assignments to variables

`SetMutableBinding` of a typed variable with a value of a subtype of its declared type: a
ReferenceError in the temporal dead zone, or a typed step after which the variable's current
type is the value's.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw writeBinding)

/-- The summary of an assignment to `x`. -/
def assignsTo (x : String) : Summary := { assigned := [x] }

section

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

theorem run_setBinding_tdz {x : String} {l : EnvLoc} {b : Binding} {v : Value} {bs : List (String × Ty)}
    (hs : StoreOK W s) (hb : BindingAt s env x l b) (hl : W.envs l = some bs) (hm : b.mutable = true)
    (hv : b.value = none) :
    run (setBinding env x v) s =
      run (throwError .reference s!"Cannot access '{x}' before initialization" : M Unit) s := by
  obtain ⟨r, hr, hbr⟩ := Logic.lookupBinding_record (hb.lookupBinding hs)
  have hi := hs.not_import hl hr hbr hm
  simp [setBinding, run_bind, Logic.run_resolve (hb.lookupBinding hs), Logic.run_getEnv hr, hbr, hv,
    run_throwError, hi]

/-- The write of `x`'s binding changes only it, which the assignment's summary allows. -/
theorem Assigns.write {x : String} {l : EnvLoc} {e : EnvRec} {b b' : Binding}
    (hr : Resolves s env x l) (he : s.env? l = some e) (hb : e.vars.lookup x = some b) :
    Assigns W s (writeBinding s l e x b') env (assignsTo x) [] := by
  intro l' bs y t e₁ e₂ _ _ he₁ he₂
  rw [writeBinding_env?' he] at he₂
  split at he₂
  · rename_i hl
    subst hl
    cases Option.some.inj (he.symm.trans he₁)
    cases he₂
    rw [lookup_updateVars]
    split
    · rename_i hy
      subst hy
      exact .inr (.inl ⟨by simp [assignsTo], hr⟩)
    · exact .inl rfl
  · rw [he₁] at he₂
    cases he₂
    exact .inl rfl

/-- Assigning a typed variable. -/
theorem setBinding_out {x : String} {vt : VarTy} {v : Value} {tnew : Ty} (ht : Typed W s env Γ σ Φ)
    (hx : Γ.lookup x = some vt) (hmut : vt.mutable = true) (hv : ValueHasType W v (tnew.subst σ))
    (hsub : sub tnew vt.ty = true) (hvv : v.Valid s) :
    Out W s env (assignsTo x) [] (fun W' _ s' => FlowOK W' s' env Γ σ (Φ.assign x tnew))
      (run (setBinding env x v) s) := by
  obtain ⟨l, b, bs, hb, hw, hm, hmut', _⟩ := ht.flow.vars x vt hx
  cases hval : b.value with
  | none =>
    rw [run_setBinding_tdz ht.store hb hw (hmut' hmut) hval]
    exact Out.throwError ht.store ht.library.toRealmOK _ _
  | some u =>
    obtain ⟨r, hr, hbr⟩ := Logic.lookupBinding_record (hb.lookupBinding ht.store)
    rw [Logic.run_setBinding (hb.lookupBinding ht.store) hr (by simp [hval]) (hmut' hmut)]
    have hp : Preserves W s (writeBinding s l r x { b with value := some v }) :=
      Preserves.write hr hbr rfl rfl
    have hs' := ht.store.write hr hbr hw hm (hv.of_subtype (sub_subst σ _ _ hsub)) hvv
    have ha := Assigns.write (W := W) (b' := { b with value := some v }) hb.1 hr hbr
    refine ⟨W, ⟨WorldExtends.refl W, hs', hp, ha, fun _ _ h h' => (by rw [h] at h'; cases h'),
      fun _ _ h h' => (by rw [h] at h'; cases h'), id⟩, ?_⟩
    have hf := ht.flow.frame ht.store (WorldExtends.refl W) hs' hp ha
      (fun _ _ h h' => by rw [h] at h'; cases h')
    refine hf.retype (fun i a hi => ?_) (fun y t' hy => ?_) ?_
    · simp only [Flow.assign, Flow.forget, Flow.weaken, Flow.capture, assignsTo, Bool.false_eq_true,
        ↓reduceIte, List.contains_nil, Bool.not_false, List.any_nil, Bool.and_self,
        List.filter_filter] at hi ⊢
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1, by simpa using (List.mem_filter.mp hi).2⟩
    · simp only [Flow.assign] at hy
      rcases List.mem_cons.mp hy with he | hy
      · cases he; simp [hx]
      · exact ht.flow.types y t' (List.mem_filter.mp hy).1
    · intro y vt' l' b' v' t' hy hb' hv' ht'
      by_cases hyx : y = x
      · subst hyx
        rw [Flow.assign_typeOf_self] at ht'
        cases ht'
        have hb₁ := hp.binding hb
        obtain ⟨c, hc, _, _⟩ := hb₁
        obtain ⟨rfl, rfl⟩ := hb'.unique hc
        rcases write_binding hr hbr hc with ⟨_, _, rfl⟩ | ⟨hne, _⟩
        · rw [bindingValue_of_value rfl] at hv'; cases hv'; exact hv
        · exact absurd ⟨rfl, rfl⟩ hne
      · rw [Flow.assign_typeOf_other Γ Φ x y tnew hyx] at ht'
        have ht'' : ((Φ.weaken Γ (assignsTo x)).forget []).typeOf Γ y = some t' := by
          rw [Flow.weaken_typeOf]
          simp [assignsTo, hyx, ht']
        exact EnvMatches.current_value (Φ := (Φ.weaken Γ (assignsTo x)).forget []) hf hy ht'' hb' hv'

theorem evalRef_ident {k : Nat} {x : String} :
    evalRef (k + 1) env (.ident x) = pure (.binding x) := by
  simp only [evalRef]

theorem getRef_binding {k : Nat} {x : String} :
    getRef (k + 1) env (.binding x) = (do pure (Ref.binding x, ← getBinding env x)) := by
  simp only [getRef]

theorem putRef_binding {k : Nat} {x : String} {v : Value} :
    putRef (k + 1) env (.binding x) v = setBinding env x v := by
  simp only [putRef]

theorem evalNamed_unnamed {k : Nat} {e : Expr} {name : JSString} (h : e.unnamed = true) :
    evalNamed (k + 1) env e name = evalExpr k env e := by
  unfold evalNamed
  split
  · simp [Expr.unnamed] at h
  · simp [Expr.unnamed] at h
  · rfl

theorem Value.Valid.write {v : Value} {l : EnvLoc} {e : EnvRec} {x : String} {b : Binding}
    (hv : v.Valid s) : v.Valid (writeBinding s l e x b) := by
  cases v <;> first | trivial | exact hv

theorem Value.Valid.of_step {W' : StoreTy} {s' : State} {v : Value} {sm : Summary}
    {inits : List String} (hst : Step W s W' s' env sm inits) (hv : v.Valid s) : v.Valid s' :=
  Value.Valid.mono hst.preserves.objs_size hv

/-- The outcome of the write that ends an assignment: the assigned value. -/
theorem setBinding_then {x : String} {vt : VarTy} {v : Value} {tnew : Ty} {res : Value}
    {R : StoreTy → Value → State → Prop} (ht : Typed W s env Γ σ Φ) (hx : Γ.lookup x = some vt)
    (hmut : vt.mutable = true) (hv : ValueHasType W v (tnew.subst σ)) (hsub : sub tnew vt.ty = true)
    (hvv : v.Valid s)
    (hR : ∀ W' s', Step W s W' s' env (assignsTo x) [] → FlowOK W' s' env Γ σ (Φ.assign x tnew) →
      R W' res s') :
    Out W s env (assignsTo x) [] R (run (setBinding env x v >>= fun _ => pure res) s) := by
  have h := Out.bind (sm₂ := {}) ht.store ht.env (setBinding_out ht hx hmut hv hsub hvv)
    (fun W' _ s' hst hf => Out.pure hst.ok (hR W' s' hst hf))
  exact h.mono (by simp) (by simp [assignsTo]) (fun _ h => h) (fun _ _ _ _ h => h)

theorem safe_assign_var {k : Nat} {P : Expr → Prop} (ih : NamedSafe P k) {x : String} {vt : VarTy}
    {v : Expr} {sv : Ty} {t f : Fl} (hx : Γ.lookup x = some vt) (hmut : vt.mutable = true)
    (hPv : P v) (hdv : HasType Γ (some Φ) v sv t f)
    (hsub : sub sv vt.ty = true) (hc : Γ.Covers (Expr.assign none (.ident x) v).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.assign none (.ident x) v).summary []
      (ExprR env Γ σ sv (Fl.placeAfter (Fl.val t f) sv (.var x)) (Fl.placeAfter (Fl.val t f) sv (.var x)))
      (run (evalExpr (k + 2) env (.assign none (.ident x) v)) s) := by
  simp only [evalExpr, Expr.isPattern, Bool.false_eq_true, ↓reduceIte, evalRef_ident]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  rw [Logic.run_bind, run_pure]
  dsimp only
  simp only [putRef_binding]
  refine Out.bind_into (sm₂ := assignsTo x) ht.store ht.env (ih (JSString.ofString x) hPv hdv hc.right ht)
    (fun W₁ val s₁ hst ⟨hvv, hty, hf⟩ => ?_)
    (fun y hy => by
      simp only [assignsTo, Summary.append_assigned, List.mem_append, List.mem_singleton] at hy ⊢
      rcases hy with hy | hy <;> simp [hy])
    (fun h => by simp [assignsTo] at h ⊢; exact h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
  refine setBinding_then (ht.next hst hf₁) hx hmut hty hsub hvv fun W' s' hst' hf' => ?_
  refine ⟨Value.Valid.of_step hst' hvv, ValueHasType.mono hst'.ext _ hty, ?_⟩
  rw [heq]
  split <;> exact hf'

/-- The value an update writes, from a value of a numeric type: a Number of the update's type. -/
theorem update_number {W : StoreTy} {σ : List (String × Ty)} {m : Number} {r n : Ty} {incr : Bool}
    (hu : ValueHasType W (.number m) (r.subst σ)) (hn : n = (if incr && sub r .nat then Ty.nat else .number)) :
    ValueHasType W (.number (if incr then Number.add m (.ofNat 1) else Number.sub m (.ofNat 1))) (n.subst σ) := by
  subst hn
  cases incr with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Ty.subst_number]
    exact ⟨_, rfl⟩
  | true =>
    rcases Bool.eq_false_or_eq_true (sub r .nat) with hnr | hnr
    · simp only [hnr, Bool.true_and, ↓reduceIte, Ty.subst_nat]
      obtain ⟨m', he, hm'⟩ := hu.nat_of_sub hnr
      rw [← Value.number.inj he] at hm'
      exact ⟨_, rfl, Number.isNatValued_add_one hm' (Number.equal_refl (Number.isNaN_ofNat 1))⟩
    · simp only [hnr, Bool.true_and, Bool.false_eq_true, ↓reduceIte, Ty.subst_number]
      exact ⟨_, rfl⟩

theorem safe_update_var {k : Nat} {x : String} {vt : VarTy} {r n : Ty}
    {incr pre : Bool} (hx : Γ.lookup x = some vt) (hmut : vt.mutable = true)
    (hτ : Φ.typeOf Γ x = some r) (hr : sub r .number = true)
    (hn : n = (if incr && sub r .nat then Ty.nat else .number)) (hsub : sub n vt.ty = true)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.update incr pre (.ident x)).summary []
      (ExprR env Γ σ (if pre then n else r) (Fl.placeAfter (some Φ) n (.var x))
        (Fl.placeAfter (some Φ) n (.var x)))
      (run (evalExpr (k + 2) env (.update incr pre (.ident x))) s) := by
  simp only [evalExpr, evalRef_ident]
  obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
  rw [Logic.run_bind, run_pure]
  dsimp only
  simp only [getRef_binding]
  cases hval : bindingValue s l x b with
  | none =>
    rw [Logic.run_bind, Logic.run_bind, run_getBinding_none ht.store hb hbs hval, run_throwError]
    exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env _ [], by simp [Value.Valid]⟩
  | some u =>
    have hu := EnvMatches.current_value (Φ := Φ) ht.flow hx hτ hb hval
    obtain ⟨m, rfl⟩ := hu.number_of_sub hr
    rw [Logic.run_bind, Logic.run_bind, run_getBinding_some ht.store hb hval]
    dsimp only
    rw [run_pure]
    dsimp only
    rw [Logic.run_bind, show run (toNumber (callFunction (k + 1)) (.number m)) s = (.ok m, s) from rfl]
    dsimp only
    simp only [putRef_binding]
    have hnew := update_number hu hn
    refine (setBinding_then ht hx hmut hnew hsub trivial fun W' s' hst' hf' => ?_).mono
      ?_ ?_ (fun _ h => h) (fun _ _ _ _ h => h)
    rotate_left
    · intro y hy; simpa [assignsTo, Expr.summary, Expr.targetSummary] using hy
    · simp [assignsTo]
    refine ⟨trivial, ?_, by rw [ite_self]; exact hf'⟩
    cases pre
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ValueHasType.mono hst'.ext _ hu
    · simp only [↓reduceIte]
      exact ValueHasType.mono hst'.ext _ hnew

theorem safe_assignOp_var {k : Nat} {P : Expr → Prop} (ih : ExprSafe P (k + 1))
    {op : BinaryOp} {x : String} {vt : VarTy} {r : Ty} {v : Expr} {sv τ : Ty} {t f : Fl}
    (hx : Γ.lookup x = some vt) (hmut : vt.mutable = true) (hτ : Φ.typeOf Γ x = some r)
    (hPv : P v) (hdv : HasType Γ (some Φ) v sv t f) (hop : binopTy op r sv = some τ)
    (hsub : sub τ vt.ty = true) (hc : Γ.Covers (Expr.assign (some op) (.ident x) v).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.assign (some op) (.ident x) v).summary []
      (ExprR env Γ σ τ (Fl.placeAfter (Fl.val t f) τ (.var x)) (Fl.placeAfter (Fl.val t f) τ (.var x)))
      (run (evalExpr (k + 2) env (.assign (some op) (.ident x) v)) s) := by
  simp only [evalExpr, evalRef_ident]
  simp only [Expr.summary, Expr.targetSummary] at hc ⊢
  obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
  rw [Logic.run_bind, run_pure]
  dsimp only
  simp only [getRef_binding]
  cases hval : bindingValue s l x b with
  | none =>
    rw [Logic.run_bind, Logic.run_bind, run_getBinding_none ht.store hb hbs hval, run_throwError]
    exact ⟨W, (Grows.push s _).step ht.store (cells_pushError ht.store ht.library.toRealmOK _)
      (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env _ [], by simp [Value.Valid]⟩
  | some u =>
    have hu := EnvMatches.current_value (Φ := Φ) ht.flow hx hτ hb hval
    rw [Logic.run_bind, Logic.run_bind, run_getBinding_some ht.store hb hval]
    dsimp only
    rw [run_pure]
    dsimp only
    refine Out.bind_into (sm₂ := assignsTo x) ht.store ht.env (ih hPv hdv hc.right ht)
      (fun W₁ val s₁ hst ⟨hvv, hty, hf⟩ => ?_)
      (fun y hy => by
        simp only [assignsTo, Summary.append_assigned, List.mem_append, List.mem_singleton] at hy ⊢
        rcases hy with hy | hy <;> simp [hy])
      (fun h => by simp [assignsTo] at h ⊢; exact h)
    obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
    obtain ⟨res, hr, hres, hresv⟩ := run_binaryOp (call := callFunction (k + 1)) (st := s₁) hop
      (ValueHasType.mono hst.ext _ hu) hty
    rw [Logic.run_bind, hr]
    dsimp only
    simp only [putRef_binding]
    refine (setBinding_then (ht.next hst hf₁) hx hmut hres hsub hresv fun W' s' hst' hf' => ?_).mono
      (fun _ h => h) (fun h => h) (fun _ h => h) (fun _ _ _ _ h => h)
    refine ⟨Value.Valid.of_step hst' hresv, ValueHasType.mono hst'.ext _ hres, ?_⟩
    rw [heq, ite_self]
    exact hf'

end

end JS.Types
