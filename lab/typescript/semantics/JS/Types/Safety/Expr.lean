import JS.Types.Safety.Flow

/-!
# Expressions

The safety of typed expressions at each fuel, from that of their parts at one less: each rule of
`HasType` evaluates to a typed outcome.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- What a typed expression's result satisfies. -/
def ExprR (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty)) (τ : Ty) (Φt Φf : Fl) :
    StoreTy → Value → State → Prop :=
  fun W v s => v.Valid s ∧ ValueHasType W v (τ.subst σ) ∧
    EnvMatches W s env Γ σ (if toBoolean v then Φt else Φf)

/-- The hypotheses under which typed code is evaluated. -/
structure Typed (W : StoreTy) (s : State) (env : EnvLoc) (Γ : Ctx) (σ : List (String × Ty))
    (Φ : Flow) : Prop where
  tvars : σ.map (·.1) = Γ.tvars
  store : StoreOK W s
  library : LibraryOK W s
  flow : FlowOK W s env Γ σ Φ
  closed : Closed σ
  closures : FragmentClosures s
  wf : Γ.WF

theorem Typed.env {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    (h : Typed W s env Γ σ Φ) : ∃ e, s.env? env = some e :=
  h.flow.this.elim fun _ hv => hv.1.exists_env

theorem Typed.next {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ Ψ : Flow}
    {sm : Summary} {inits : List String} (h : Typed W s env Γ σ Φ)
    (hst : Step W s W₁ s₁ env sm inits) (hf : FlowOK W₁ s₁ env Γ σ Ψ) : Typed W₁ s₁ env Γ σ Ψ :=
  ⟨h.tvars, hst.ok, h.library.step hst, hf, h.closed, hst.closures h.closures, h.wf⟩

/-- Typed expressions satisfying `P` are safe with fuel `k`. -/
def ExprSafe (P : Expr → Prop) (k : Nat) : Prop :=
  ∀ {Γ σ Φ e τ Φt Φf W s env}, P e → HasType Γ (some Φ) e τ Φt Φf → Γ.Covers e.summary →
    Typed W s env Γ σ Φ → Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalExpr k env e) s)

/-- Typed expressions satisfying `P` are safe with fuel `k + 1` when evaluated with a name for an
anonymous function they may be. -/
def NamedSafe (P : Expr → Prop) (k : Nat) : Prop :=
  ∀ {Γ σ Φ e τ Φt Φf W s env} (name : JSString), P e → HasType Γ (some Φ) e τ Φt Φf →
    Γ.Covers e.summary → Typed W s env Γ σ Φ →
    Out W s env e.summary [] (ExprR env Γ σ τ Φt Φf) (run (evalNamed (k + 1) env e name) s)

theorem Ctx.Covers.left {Γ : Ctx} {a b : Summary} (h : Γ.Covers (a ++ b)) : Γ.Covers a :=
  fun y hy => h y (List.mem_append_left _ hy)

theorem Ctx.Covers.right {Γ : Ctx} {a b : Summary} (h : Γ.Covers (a ++ b)) : Γ.Covers b :=
  fun y hy => h y (List.mem_append_right _ hy)

/-- Outcomes along `bind`, into a summary that covers both parts'. -/
theorem Out.bind_into {α β : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm₁ sm₂ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop}
    {c : M α} {d : α → M β} (hs : StoreOK W s) (henv : ∃ e, s.env? env = some e)
    (h₁ : Out W s env sm₁ [] R₁ (run c s))
    (h₂ : ∀ W₁ a s₁, Step W s W₁ s₁ env sm₁ [] → R₁ W₁ a s₁ →
      Out W₁ s₁ env sm₂ [] R (run (d a) s₁))
    (ha : ∀ x ∈ sm₁.assigned ++ sm₂.assigned, x ∈ sm.assigned)
    (hc : (sm₁.calls || sm₂.calls) = true → sm.calls = true) :
    Out W s env sm [] R (run (c >>= d) s) :=
  (Out.bind hs henv h₁ h₂).mono ha hc (fun _ h => h) (fun _ _ _ _ h => h)

/-- The value of an initialized binding refers to an existing object. -/
theorem BindingAt.valid {W : StoreTy} {s : State} {env l : EnvLoc} {x : String} {b : Binding}
    {v : Value} (hs : StoreOK W s) (h : BindingAt s env x l b) (hv : bindingValue s l x b = some v) :
    v.Valid s := by
  obtain ⟨_, e, he, hb⟩ := h
  cases hbv : b.value with
  | some w =>
    rw [bindingValue_of_value hbv] at hv
    cases hv
    exact (hs.cells.envs l e he).vars (x, b) (lookup_mem hb) _ hbv
  | none =>
    obtain ⟨_, t, y, et, b', _, _, het, hy, hv'⟩ := bindingValue_import hbv hv
    exact (hs.cells.envs t et het).vars (y, b') (lookup_mem hy) v hv'

theorem ThisIs.valid {W : StoreTy} {s : State} {env : EnvLoc} {v : Value} (hs : StoreOK W s)
    (h : ThisIs s env v) : v.Valid s := by
  induction h with
  | here he ht hv => exact ((hs.cells.envs _ _ he).this _ ht).1 _ hv
  | outer _ _ _ _ ih => exact ih

theorem expr_zero (P : Expr → Prop) : ExprSafe P 0 := by
  intro Γ σ Φ e τ Φt Φf W s env _ _ _ _
  simp only [evalExpr, run_throw]
  trivial

section cases

variable {k : Nat} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State}
  {env : EnvLoc}

theorem ExprR.of_flow {τ : Ty} {v : Value} (hv : v.Valid s) (hty : ValueHasType W v (τ.subst σ))
    (h : FlowOK W s env Γ σ Φ) : ExprR env Γ σ τ (some Φ) (some Φ) W v s :=
  ⟨hv, hty, by split <;> exact h⟩

theorem ExprR.of_val {τ : Ty} {v : Value} {t f : Fl} (hv : v.Valid s)
    (hty : ValueHasType W v (τ.subst σ)) (h : EnvMatches W s env Γ σ (Fl.val t f)) :
    ExprR env Γ σ τ (Fl.val t f) (Fl.val t f) W v s :=
  ⟨hv, hty, by split <;> exact h⟩

theorem safe_num {n : Number} {l : Lit} (hl : Lit.ofNumber? n = some l) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.num n).summary [] (ExprR env Γ σ (.lit l) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.num n)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; exact ValueHasType.ofNumber hl) ht.flow)

theorem safe_nan {n : Number} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.num n).summary [] (ExprR env Γ σ .number (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.num n)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_number]; exact ⟨n, rfl⟩) ht.flow)

theorem safe_str {str : JSString} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.str str).summary [] (ExprR env Γ σ (.lit (.str str)) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.str str)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; rfl) ht.flow)

theorem safe_bool {b : Bool} (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.bool b).summary [] (ExprR env Γ σ (.lit (.bool b)) (some Φ) (some Φ))
      (run (evalExpr (k + 1) env (.bool b)) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_lit]; rfl) ht.flow)

theorem safe_null (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.null.summary [] (ExprR env Γ σ .null (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .null) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_null]; rfl) ht.flow)

theorem safe_undefined (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.undefined.summary [] (ExprR env Γ σ .undefined (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .undefined) s) := by
  simp only [evalExpr]
  exact Out.pure ht.store (.of_flow trivial (by rw [Ty.subst_undefined]; rfl) ht.flow)

theorem safe_ident {x : String} {vt : VarTy} {τ : Ty} (hx : Γ.lookup x = some vt)
    (hτ : Φ.typeOf Γ x = some τ) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.ident x).summary []
      (ExprR env Γ σ τ (Φ.refine x (τ.narrowTruthy true)) (Φ.refine x (τ.narrowTruthy false)))
      (run (evalExpr (k + 1) env (.ident x)) s) := by
  simp only [evalExpr]
  obtain ⟨l, b, bs, hb, hbs, _⟩ := ht.flow.vars x vt hx
  cases hv : bindingValue s l x b with
  | none =>
    rw [run_getBinding_none ht.store hb hbs hv]
    exact Out.throwError ht.store ht.library.toRealmOK _ _
  | some v =>
    rw [run_getBinding_some ht.store hb hv]
    have hf : EnvMatches W s env Γ σ (some Φ) := ht.flow
    refine Out.pure ht.store ⟨hb.valid ht.store hv, hf.current_value hx hτ hb hv, ?_⟩
    cases htest : toBoolean v
    · exact hf.narrowTruthy hx hτ hb hv htest
    · exact hf.narrowTruthy hx hτ hb hv htest

theorem safe_this (ht : Typed W s env Γ σ Φ) :
    Out W s env Expr.this.summary [] (ExprR env Γ σ Γ.this (some Φ) (some Φ))
      (run (evalExpr (k + 1) env .this) s) := by
  simp only [evalExpr]
  obtain ⟨v, hv, hty⟩ := ht.flow.this
  rw [run_resolveThis ht.store hv]
  exact Out.pure ht.store (.of_flow (hv.valid ht.store) hty ht.flow)

theorem nonNullish_subst {v : Value} {t : Ty} (hv : ValueHasType W v (t.subst σ))
    (hu : v ≠ .undefined) (hn : v ≠ .null) : ValueHasType W v (t.nonNullish.subst σ) := by
  obtain ⟨m, hm, hmv⟩ := (ValueHasType.subst_members_iff W v σ t).mp hv
  unfold Ty.nonNullish
  refine ValueHasType.subst_ofMembers_iff.mpr ⟨m, List.mem_filter.mpr ⟨hm, ?_⟩, hmv⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro rfl; exact hu (by simpa [ValueHasType] using hmv)
  · rintro rfl; exact hn (by simpa [ValueHasType] using hmv)

theorem run_getObj {l : Loc} {o : Obj} (ho : s.obj? l = some o) : run (getObj l) s = (.ok o, s) := by
  simp [getObj, run_bind, Logic.run_get, ho]

theorem Value.Valid.obj? {v : Value} {l : Loc} (hv : v.Valid s) (h : v = .object l) :
    ∃ o, s.obj? l = some o := by
  subst h
  have hl : l < s.objs.size := hv
  exact ⟨s.objs[l], by simp [State.obj?, hl]⟩

theorem run_isCallable {v : Value} (hv : v.Valid s) : ∃ b, run (isCallable v) s = (.ok b, s) := by
  cases v with
  | object l =>
    obtain ⟨o, ho⟩ := Value.Valid.obj? (v := .object l) hv rfl
    simp only [isCallable, run_bind, run_getObj ho]
    split <;> exact ⟨_, rfl⟩
  | _ => exact ⟨false, rfl⟩

theorem safe_seq {P : Expr → Prop} (ih : ExprSafe P k) {a b : Expr} (hPa : P a) (hPb : P b) {sa t : Ty} {at' af bt bf : Fl}
    (ha : HasType Γ (some Φ) a sa at' af) (hb : HasType Γ (Fl.val at' af) b t bt bf)
    (hc : Γ.Covers (Expr.seq a b).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.seq a b).summary [] (ExprR env Γ σ t bt bf)
      (run (evalExpr (k + 1) env (.seq a b)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into ht.store ht.env (ih hPa ha hc.left ht) (fun W₁ v s₁ hst ⟨_, _, hf⟩ => ?_)
    (fun _ h => h) (fun h => h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hf.val hst.ok).some_of
  rw [heq] at hb
  exact ih hPb hb hc.right (ht.next hst hf₁)

theorem safe_numeric {P : Expr → Prop} (ih : ExprSafe P k) {op : UnaryOp} {e : Expr} {τ : Ty} {t f : Fl}
    (hop : op = .neg ∨ op = .plus ∨ op = .bitNot) (hPe : P e) (he : HasType Γ (some Φ) e τ t f)
    (hsub : sub τ .number = true) (hc : Γ.Covers (Expr.unary op e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary op e).summary [] (ExprR env Γ σ .number (Fl.val t f) (Fl.val t f))
      (run (evalExpr (k + 1) env (.unary op e)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hPe he hc ht)
    (fun W₁ v s₁ hst ⟨_, hty, hf⟩ => ?_) (by simp) (by simp)
  have hnum := hty.of_subtype (sub_subst σ _ _ hsub)
  rw [Ty.subst_number] at hnum
  obtain ⟨n, rfl⟩ := hnum
  have hR := ExprR.of_val (τ := .number) (σ := σ) (env := env) (Γ := Γ) (v := .number n) trivial
    (by rw [Ty.subst_number]; exact ⟨_, rfl⟩) (hf.val hst.ok)
  rcases hop with rfl | rfl | rfl <;> simp only [unaryOp, toNumber, run_bind, run_pure]
  · exact Out.pure hst.ok (.of_val trivial (by rw [Ty.subst_number]; exact ⟨_, rfl⟩) (hf.val hst.ok))
  · exact Out.pure hst.ok hR
  · exact Out.pure hst.ok (.of_val trivial (by rw [Ty.subst_number]; exact ⟨_, rfl⟩) (hf.val hst.ok))

theorem safe_not {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hPe : P e) (he : HasType Γ (some Φ) e τ t f) (hc : Γ.Covers (Expr.unary .not e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary .not e).summary [] (ExprR env Γ σ .boolean f t)
      (run (evalExpr (k + 1) env (.unary .not e)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hPe he hc ht)
    (fun W₁ v s₁ hst ⟨_, _, hf⟩ => ?_) (by simp) (by simp)
  simp only [unaryOp, run_pure]
  refine Out.pure hst.ok ⟨trivial, by rw [Ty.subst_boolean]; exact ⟨_, rfl⟩, ?_⟩
  cases hb : toBoolean v <;> simp_all [toBoolean]

theorem safe_void {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hPe : P e) (he : HasType Γ (some Φ) e τ t f) (hc : Γ.Covers (Expr.unary .void e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary .void e).summary [] (ExprR env Γ σ .undefined (Fl.val t f) (Fl.val t f))
      (run (evalExpr (k + 1) env (.unary .void e)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hPe he hc ht)
    (fun W₁ v s₁ hst ⟨_, _, hf⟩ => ?_) (by simp) (by simp)
  simp only [unaryOp, run_pure]
  exact Out.pure hst.ok (.of_val trivial (by rw [Ty.subst_undefined]; rfl) (hf.val hst.ok))

theorem safe_typeof {P : Expr → Prop} (ih : ExprSafe P k) {e : Expr} {τ : Ty} {t f : Fl}
    (hPe : P e) (he : HasType Γ (some Φ) e τ t f) (hc : Γ.Covers (Expr.unary .typeof e).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.unary .typeof e).summary [] (ExprR env Γ σ .string (Fl.val t f) (Fl.val t f))
      (run (evalExpr (k + 1) env (.unary .typeof e)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := {}) ht.store ht.env (ih hPe he hc ht)
    (fun W₁ v s₁ hst ⟨hv, _, hf⟩ => ?_) (by simp) (by simp)
  obtain ⟨b, hb⟩ := run_isCallable (s := s₁) hv
  simp only [unaryOp, typeOf, run_bind, hb, run_pure]
  exact Out.pure hst.ok (.of_val trivial (by rw [Ty.subst_string]; exact ⟨_, rfl⟩) (hf.val hst.ok))

theorem safe_cond {P : Expr → Prop} (ih : ExprSafe P k) {c a b : Expr} {sc t u : Ty} {ct cf at' af bt bf : Fl}
    (hPc : P c) (hPa : P a) (hPb : P b) (hdc : HasType Γ (some Φ) c sc ct cf) (hda : HasType Γ ct a t at' af)
    (hdb : HasType Γ cf b u bt bf) (hc : Γ.Covers (Expr.cond c a b).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.cond c a b).summary []
      (ExprR env Γ σ (Ty.join t u) (Fl.join at' bt) (Fl.join af bf))
      (run (evalExpr (k + 1) env (.cond c a b)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := a.summary ++ b.summary) ht.store ht.env (ih hPc hdc hc.left.left ht)
    (fun W₁ v s₁ hst ⟨_, _, hf⟩ => ?_)
    (fun x hx => by
      simp only [Summary.append_assigned, List.mem_append] at hx ⊢
      rcases hx with h | h | h <;> simp [h])
    (fun h => by
      simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
      rcases h with h | h | h <;> simp [h])
  cases hb : toBoolean v
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    obtain ⟨Φ₁, rfl, hf₁⟩ := hf.some_of
    refine (ih hPb hdb hc.right (ht.next hst hf₁)).mono (fun _ hx => List.mem_append_right _ hx)
      (fun h => by simp [h]) (fun _ h => h) ?_
    intro W₂ v₂ s₂ hst₂ ⟨hv₂, hty₂, hf₂⟩
    refine ⟨hv₂, ValueHasType.subst_join_iff.mpr (.inr hty₂), ?_⟩
    split
    · rename_i h; simp only [h, ↓reduceIte] at hf₂; exact hf₂.join_right _ hst₂.ok
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hf₂; exact hf₂.join_right _ hst₂.ok
  · simp only [hb, ↓reduceIte] at hf ⊢
    obtain ⟨Φ₁, rfl, hf₁⟩ := hf.some_of
    refine (ih hPa hda hc.left.right (ht.next hst hf₁)).mono (fun _ hx => List.mem_append_left _ hx)
      (fun h => by simp [h]) (fun _ h => h) ?_
    intro W₂ v₂ s₂ hst₂ ⟨hv₂, hty₂, hf₂⟩
    refine ⟨hv₂, ValueHasType.subst_join_iff.mpr (.inl hty₂), ?_⟩
    split
    · rename_i h; simp only [h, ↓reduceIte] at hf₂; exact hf₂.join_left _ hst₂.ok
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hf₂; exact hf₂.join_left _ hst₂.ok

theorem safe_and {P : Expr → Prop} (ih : ExprSafe P k) {a b : Expr} (hPa : P a) (hPb : P b) {sa t : Ty} {at' af bt bf : Fl}
    (hda : HasType Γ (some Φ) a sa at' af) (hdb : HasType Γ at' b t bt bf)
    (hc : Γ.Covers (Expr.logical .and a b).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.logical .and a b).summary []
      (ExprR env Γ σ (Ty.join (sa.narrowTruthy false) t) bt (Fl.join af bf))
      (run (evalExpr (k + 1) env (.logical .and a b)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := b.summary) ht.store ht.env (ih hPa hda hc.left ht)
    (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
  cases hb : toBoolean v
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    refine Out.pure hst.ok ⟨hv, ValueHasType.subst_join_iff.mpr (.inl (hty.narrowTruthy_subst hb)), ?_⟩
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact hf.join_left _ hst.ok
  · simp only [hb, ↓reduceIte] at hf ⊢
    obtain ⟨Φ₁, rfl, hf₁⟩ := hf.some_of
    refine (ih hPb hdb hc.right (ht.next hst hf₁)).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
    intro W₂ v₂ s₂ hst₂ ⟨hv₂, hty₂, hf₂⟩
    refine ⟨hv₂, ValueHasType.subst_join_iff.mpr (.inr hty₂), ?_⟩
    split
    · rename_i h; simp only [h, ↓reduceIte] at hf₂; exact hf₂
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hf₂; exact hf₂.join_right _ hst₂.ok

theorem safe_or {P : Expr → Prop} (ih : ExprSafe P k) {a b : Expr} (hPa : P a) (hPb : P b) {sa t : Ty} {at' af bt bf : Fl}
    (hda : HasType Γ (some Φ) a sa at' af) (hdb : HasType Γ af b t bt bf)
    (hc : Γ.Covers (Expr.logical .or a b).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.logical .or a b).summary []
      (ExprR env Γ σ (Ty.join (sa.narrowTruthy true) t) (Fl.join at' bt) bf)
      (run (evalExpr (k + 1) env (.logical .or a b)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := b.summary) ht.store ht.env (ih hPa hda hc.left ht)
    (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
  cases hb : toBoolean v
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hf ⊢
    obtain ⟨Φ₁, rfl, hf₁⟩ := hf.some_of
    refine (ih hPb hdb hc.right (ht.next hst hf₁)).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
    intro W₂ v₂ s₂ hst₂ ⟨hv₂, hty₂, hf₂⟩
    refine ⟨hv₂, ValueHasType.subst_join_iff.mpr (.inr hty₂), ?_⟩
    split
    · rename_i h; simp only [h, ↓reduceIte] at hf₂; exact hf₂.join_right _ hst₂.ok
    · rename_i h; simp only [h, Bool.false_eq_true, ↓reduceIte] at hf₂; exact hf₂
  · simp only [hb, ↓reduceIte] at hf ⊢
    refine Out.pure hst.ok ⟨hv, ValueHasType.subst_join_iff.mpr (.inl (hty.narrowTruthy_subst hb)), ?_⟩
    simp only [hb, ↓reduceIte]
    exact hf.join_left _ hst.ok

theorem safe_nullish {P : Expr → Prop} (ih : ExprSafe P k) {a b : Expr} (hPa : P a) (hPb : P b) {sa t : Ty} {at' af bt bf : Fl}
    (hda : HasType Γ (some Φ) a sa at' af) (hdb : HasType Γ (Fl.val at' af) b t bt bf)
    (hc : Γ.Covers (Expr.logical .nullish a b).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.logical .nullish a b).summary []
      (ExprR env Γ σ (Ty.join sa.nonNullish t) (Fl.join (Fl.val at' af) (Fl.val bt bf))
        (Fl.join (Fl.val at' af) (Fl.val bt bf)))
      (run (evalExpr (k + 1) env (.logical .nullish a b)) s) := by
  simp only [evalExpr]
  simp only [Expr.summary] at hc ⊢
  refine Out.bind_into (sm₂ := b.summary) ht.store ht.env (ih hPa hda hc.left ht)
    (fun W₁ v s₁ hst ⟨hv, hty, hf⟩ => ?_) (fun _ h => h) (fun h => h)
  have hval := hf.val hst.ok
  have nullish : Out W₁ s₁ env b.summary []
      (ExprR env Γ σ (Ty.join sa.nonNullish t) (Fl.join (Fl.val at' af) (Fl.val bt bf))
        (Fl.join (Fl.val at' af) (Fl.val bt bf))) (run (evalExpr k env b) s₁) := by
    obtain ⟨Φ₁, heq, hf₁⟩ := hval.some_of
    rw [heq] at hdb
    refine (ih hPb hdb hc.right (ht.next hst hf₁)).mono (fun _ h => h) (fun h => h) (fun _ h => h) ?_
    intro W₂ v₂ s₂ hst₂ ⟨hv₂, hty₂, hf₂⟩
    refine .of_val hv₂ (ValueHasType.subst_join_iff.mpr (.inr hty₂)) ?_
    exact (hf₂.val hst₂.ok).join_right _ hst₂.ok
  have other (hu : v ≠ .undefined) (hn : v ≠ .null) : Out W₁ s₁ env b.summary []
      (ExprR env Γ σ (Ty.join sa.nonNullish t) (Fl.join (Fl.val at' af) (Fl.val bt bf))
        (Fl.join (Fl.val at' af) (Fl.val bt bf))) (run (pure v : M Value) s₁) :=
    Out.pure hst.ok (.of_val hv (ValueHasType.subst_join_iff.mpr
      (.inl (nonNullish_subst hty hu hn))) (hval.join_left _ hst.ok))
  cases v with
  | undefined => exact nullish
  | null => exact nullish
  | _ => exact other (by simp) (by simp)

end cases

end JS.Types
