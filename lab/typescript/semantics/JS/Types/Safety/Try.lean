import JS.Types.Safety.Loop

/-!
# `try` statements

A `try` statement runs its block; a `throw` out of the block runs the handler from the facts that
hold anywhere in the block, and the finalizer runs from the facts that hold anywhere in the block
and the handler. A normal finalizer passes on the earlier completion, its facts weakened by the
finalizer; an abrupt one replaces it.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The outcome of a part of a `try` statement, with a `throw` turned into a valid value. -/
def TryR (R : StoreTy → Completion → State → Prop) : StoreTy → Except Value Completion → State → Prop :=
  fun W r s => match r with
  | .ok c => R W c s
  | .error v => v.Valid s

/-- A `throw` turned into a value; other aborts propagate. -/
def catchAbort : Abort → M (Except Value Completion)
  | .throw v => Pure.pure (.error v)
  | a => throw a

theorem Out.catchThrow {W : StoreTy} {s : State} {env : EnvLoc} {sm : Summary}
    {R : StoreTy → Completion → State → Prop} {c : M Completion} (h : Out W s env sm [] R (run c s)) :
    Out W s env sm [] (TryR R) (run (tryCatch (do let x ← c; Pure.pure (Except.ok x)) catchAbort) s) := by
  rw [Logic.run_tryCatch, run_bind]
  rcases hc : run c s with ⟨r, s'⟩
  rw [hc] at h
  rcases r with e | a
  · cases e with
    | throw v =>
      obtain ⟨W', hst, hthv⟩ := h
      exact ⟨W', hst, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W', hst, hr⟩ := h
    exact ⟨W', hst, hr⟩

/-- Outcomes along `bind`, from a fixed start, into a summary that covers the first part's. -/
theorem Out.bind_wide {α β : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm₁ sm : Summary}
    {R₁ : StoreTy → α → State → Prop} {R : StoreTy → β → State → Prop} {c : M α} {d : α → M β}
    (h₁ : Out W s env sm₁ [] R₁ (run c s)) (ha : ∀ x ∈ sm₁.assigned, x ∈ sm.assigned)
    (hca : sm₁.calls = true → sm.calls = true)
    (h₂ : ∀ W₁ a s₁, Step W s W₁ s₁ env sm₁ [] → R₁ W₁ a s₁ → Out W s env sm [] R (run (d a) s₁)) :
    Out W s env sm [] R (run (c >>= d) s) := by
  rw [run_bind]
  rcases hc : run c s with ⟨r, s₁⟩
  rw [hc] at h₁
  rcases r with e | a
  · cases e with
    | throw v => obtain ⟨W₁, hst, hthv⟩ := h₁; exact ⟨W₁, hst.mono ha hca (fun _ h => h), hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h₁
  · obtain ⟨W₁, hst, hr⟩ := h₁
    exact h₂ W₁ a s₁ hst hr

theorem StmtR.join_left {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ₁ Φ₂ : Fl} {J₁ J₂ : Jumps}
    {W : StoreTy} {c : Completion} {s : State} (hs : StoreOK W s) (h : StmtR env Γ σ Φ₁ J₁ W c s) :
    StmtR env Γ σ (Fl.join Φ₁ Φ₂) (J₁ ++ J₂) W c s := by
  cases c with
  | normal => exact EnvMatches.join_left _ h hs
  | brk l => obtain ⟨Ψ, hm, hf⟩ := h; exact ⟨Ψ, List.mem_append_left _ hm, hf⟩
  | cont l => obtain ⟨Ψ, hm, hf⟩ := h; exact ⟨Ψ, List.mem_append_left _ hm, hf⟩
  | ret v => exact h

theorem StmtR.join_right {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ₁ Φ₂ : Fl} {J₁ J₂ : Jumps}
    {W : StoreTy} {c : Completion} {s : State} (hs : StoreOK W s) (h : StmtR env Γ σ Φ₂ J₂ W c s) :
    StmtR env Γ σ (Fl.join Φ₁ Φ₂) (J₁ ++ J₂) W c s := by
  cases c with
  | normal => exact EnvMatches.join_right _ h hs
  | brk l => obtain ⟨Ψ, hm, hf⟩ := h; exact ⟨Ψ, List.mem_append_right _ hm, hf⟩
  | cont l => obtain ⟨Ψ, hm, hf⟩ := h; exact ⟨Ψ, List.mem_append_right _ hm, hf⟩
  | ret v => exact h

/-- Facts that held before code with summary `sm`, weakened by it, hold after a step of it. -/
theorem FlowOK.after {W W' : StoreTy} {s s' : State} {env : EnvLoc} {Γ : Ctx} {σ} {Φ : Flow}
    {sm : Summary} (h : FlowOK W s env Γ σ Φ) (hs : StoreOK W s) (hst : Step W s W' s' env sm []) :
    FlowOK W' s' env Γ σ (Φ.weaken Γ sm) := by
  have := h.frame hs hst.ext hst.ok hst.preserves hst.assigns hst.newEnvs
  rwa [Flow.forget_nil] at this

theorem Ctx.extend_nil (Γ : Ctx) : Γ.extend [] = Γ := by
  cases Γ; simp [Ctx.extend]

theorem Flow.drop_nil (Φ : Flow) : Φ.drop [] = Φ := by
  simp only [Flow.drop, Flow.forget_nil, List.contains_nil, Bool.not_false]
  have h {α : Type} (l : List α) : l.filter (fun _ => true) = l := List.filter_eq_self.mpr (by simp)
  rw [h, h]

theorem scopeState_nil {s : State} {r₀ : EnvRec} (hr₀ : r₀.vars = []) : scopeState s r₀ [] = s.pushEnv r₀ := by
  have hr : scopeRec r₀ s.objs.size [] = r₀ := by
    cases r₀; simp_all [scopeRec, declared, lexicalNames, functionDecls, Logic.functionBindings]
  simp [scopeState, hr, State.pushEnv, functionDecls, fnObjs]

/-- A block of the fragment evaluated by `evalBlock`. -/
theorem safe_evalBlock {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {body : List Stmt} {Φ' : Fl}
    {J : Jumps} {W : StoreTy} {s : State} {env : EnvLoc}
    (hfo : Stmt.listInFragment body = true) (hsc : HasScope Γ (some Φ) body Φ' J)
    (hc : Γ.Covers (Stmt.summaries body)) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.summaries body) [] (StmtR env Γ σ Φ' J) (run (evalBlock k env body) s) := by
  cases k with
  | zero => simp only [evalBlock, run_throw]; trivial
  | succ k =>
    rw [show evalBlock (k + 1) env body = evalLabeled (k + 1) env [] (.block body) by
      simp only [evalLabeled, evalBlock]]
    exact safe_block (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega)) hfo hsc hc ht

/-- A `catch` clause without a parameter: its block, in a record of its own. -/
theorem safe_catch {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {body : List Stmt} {Φ' : Fl}
    {J : Jumps} {W : StoreTy} {s : State} {env : EnvLoc} {v : Value}
    (hfo : Stmt.listInFragment body = true) (hsc : HasScope Γ (some Φ) body Φ' J)
    (hc : Γ.Covers (Stmt.summaries body)) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.summaries body) [] (StmtR env Γ σ Φ' J) (run (evalCatch (k + 1) env none body v) s) := by
  simp only [evalCatch]
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  obtain ⟨e₀, he₀⟩ := ht.env
  have hwf₀ : Logic.EnvWF s s.envs.size { outer := some env } :=
    ⟨fun o ho => by cases ho; exact Logic.lt_of_env? he₀, fun _ h => by simp at h, fun _ h => by cases h⟩
  have hthis : ∃ v, ThisIs (s.pushEnv (scopeRec { outer := some env } s.objs.size [])) s.envs.size v ∧
      ValueHasType W v (Γ.this.subst σ) := by
    obtain ⟨v, hv, hvt⟩ := ht.flow.this
    exact ⟨v, .outer pushEnv_env?_new rfl rfl ((Preserves.pushEnv (W := W)).this hv), hvt⟩
  obtain ⟨hen, hflow⟩ := scope_entry (r₀ := { outer := some env }) (body := []) (decls := []) (Ψ := Φ)
    ht.store ht.library ht.env rfl rfl rfl rfl hwf₀ ht.tvars ht.closed (by rw [Ctx.extend_nil]; exact ht.wf)
    (by simp [Ctx.fresh]) (fun _ _ h => by simp [lexicalNames] at h) (fun _ _ h => by simp at h)
    (fun _ h => by simp [functionDecls] at h) (by simp [lexicalNames, functionDecls])
    (fun _ h => by simp [functionDecls] at h) (fun _ h => by simp [functionDecls] at h) rfl
    ht.flow.vars ht.flow.scope ht.flow.types ht.flow.bounds hthis rfl rfl
  rw [scopeState_nil rfl] at hen hflow
  rw [Ctx.extend_nil] at hflow
  have ht₁ : Typed _ (s.pushEnv { outer := some env }) s.envs.size Γ σ Φ :=
    ⟨ht.tvars, hen.ok, ht.library.step hen, hflow, ht.closed, hen.closures ht.closures, ht.wf⟩
  have ho := safe_evalBlock (k := k) (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega)) hfo hsc hc ht₁
  have hn₁ : (s.pushEnv { outer := some env }).env? s.envs.size = some { outer := some env } := pushEnv_env?_new
  generalize run (evalBlock k s.envs.size body) (s.pushEnv { outer := some env }) = r at ho ⊢
  rcases r with ⟨res, s₃⟩
  cases res with
  | ok c =>
    obtain ⟨W₃, hst, hR⟩ := ho
    have hb := Step.scope ht.store ht.env hen hn₁ rfl hst
    have hx := StmtR.exit (decls := []) (by simp [Ctx.fresh]) ht.store ht.flow hn₁ rfl rfl (fun _ _ => rfl)
      hst hb (by rw [Ctx.extend_nil]; exact hR)
    refine ⟨W₃, hb, ?_⟩
    simp only [List.map_nil, Flow.drop_nil] at hx
    cases Φ' <;> simpa [Jumps.mapFlows, Flow.drop_nil] using hx
  | error a =>
    cases a with
    | throw v =>
      obtain ⟨W₃, hst, hthv⟩ := ho
      exact ⟨W₃, Step.scope ht.store ht.env hen hn₁ rfl hst, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact ho

/-- The scope of a `catch` parameter `p`: that of a block declaring `p` with `let`. -/
def catchScope (p : Pattern) : List Stmt := [.decl .let [(p, none)]]

theorem lexicalNames_catchScope (p : Pattern) : lexicalNames (catchScope p) = p.names.map (·, true) := by
  simp [catchScope, lexicalNames, Pattern.boundNames_eq]

theorem run_catchParam {k : Nat} {env : EnvLoc} {p : Pattern} {body : List Stmt} {v : Value} {s : State}
    (hnd : p.boundNames.Nodup) :
    run (evalCatch (k + 1) env (some p) body v) s =
      run (bindPattern k s.envs.size .init p v >>= fun _ => evalBlock k s.envs.size body)
        (scopeState s { outer := some env } (catchScope p)) := by
  have hi := run_instantiate (s := s) (r₀ := { outer := some env }) (fun _ _ => rfl) (body := catchScope p)
    (by simpa [catchScope, lexicalNames, functionDecls, List.map_map, Function.comp_def] using hnd)
    (by simp [catchScope, functionDecls])
  simp only [instantiateLexical, catchScope, lexicalNames, functionDecls, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_cons, List.filterMap_nil, List.forIn_nil, List.forIn_map, pure_bind,
    bind_pure_unit] at hi
  simp only [evalCatch]
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  rw [run_bind]
  simp only [State.pushEnv] at hi
  rw [hi]
  rfl

/-- A `catch` clause with a parameter `p`: its block, in a record that binds `p` to the thrown
value. -/
theorem safe_catchParam {k : Nat} (ihe : ∀ j ≤ k + 1, ExprSafe FragmentExpr j)
    (ihs : ∀ j ≤ k + 1, StmtSafe FragmentStmt j) {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {p : Pattern}
    {body : List Stmt} {decls : List (String × VarTy)} {Φ₁ Φ' : Fl} {J : Jumps} {W : StoreTy} {s : State}
    {env : EnvLoc} {v : Value}
    (hfp : p.inFragment = true) (hfo : Stmt.listInFragment body = true) (hn : decls.map (·.1) = p.names)
    (hm : decls.all (fun d => d.2.mutable && d.2.ty == .unknown) = true)
    (hfresh : Γ.fresh (decls.map (·.1)) = true)
    (hb : BindsPattern (Γ.extend decls) (some (Φ.declare p.names)) p .unknown 0 Φ₁)
    (hsc : HasScope (Γ.extend decls) Φ₁ body Φ' J)
    (hc : Γ.Covers (p.summary ++ Stmt.summaries body)) (ht : Typed W s env Γ σ Φ) (hvv : v.Valid s) :
    Out W s env (p.summary ++ Stmt.summaries body) []
      (StmtR env Γ σ (Φ'.map (·.drop p.names)) (J.mapFlows (·.drop p.names)))
      (run (evalCatch (k + 2) env (some p) body v) s) := by
  have hdnd := fresh_nodup hfresh
  have hpnd : p.names.Nodup := hn ▸ hdnd
  have hm' : ∀ d ∈ decls, d.2.mutable = true ∧ d.2.ty = .unknown := by
    intro d hd
    have := List.all_eq_true.mp hm d hd
    simpa using this
  have hdw : decls.all (Γ.wf ·.2.ty) = true :=
    List.all_eq_true.mpr fun d hd => by rw [(hm' d hd).2]; simp [Ctx.wf, Ty.freeVars]
  have hwfΓ : (Γ.extend decls).WF := ht.wf.extend hdw (fresh_arguments hfresh)
  rw [run_catchParam (by simpa [Pattern.boundNames_eq] using hpnd)]
  obtain ⟨e₀, he₀⟩ := ht.env
  have hwf₀ : Logic.EnvWF s s.envs.size { outer := some env } :=
    ⟨fun o ho => by cases ho; exact Logic.lt_of_env? he₀, fun _ h => by simp at h, fun _ h => by cases h⟩
  have hnd : ((lexicalNames (catchScope p)).map (·.1) ++ (functionDecls (catchScope p)).map (·.1)).Nodup := by
    rw [lexicalNames_catchScope]
    simpa [catchScope, functionDecls, List.map_map, Function.comp_def] using hpnd
  have hthis : ∃ v, ThisIs (s.pushEnv (scopeRec { outer := some env } s.objs.size (catchScope p))) s.envs.size v ∧
      ValueHasType W v (Γ.this.subst σ) := by
    obtain ⟨v, hv, hvt⟩ := ht.flow.this
    exact ⟨v, .outer pushEnv_env?_new rfl rfl ((Preserves.pushEnv (W := W)).this hv), hvt⟩
  have hmemd : ∀ y, y ∈ p.names → ∃ vt, decls.lookup y = some vt ∧ vt.mutable = true := by
    intro y hy
    rw [← hn] at hy
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    exact ⟨d.2, nodup_mem_lookup hdnd hd, (hm' d hd).1⟩
  obtain ⟨hen, hflow⟩ := scope_entry (r₀ := { outer := some env }) (body := catchScope p)
    (decls := decls) (Ψ := Φ.declare p.names)
    ht.store ht.library ht.env rfl rfl rfl rfl hwf₀ ht.tvars ht.closed hwfΓ hfresh
    (fun y m h => by
      rw [lexicalNames_catchScope] at h
      obtain ⟨y', hy', he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hmemd y' hy')
    (fun y vt' h => by
      have hy : y ∈ decls.map (·.1) := List.mem_map.mpr ⟨(y, vt'), lookup_mem h, rfl⟩
      rw [hn] at hy
      exact .inl (by rw [lexicalNames_catchScope]; simpa [List.map_map, Function.comp_def] using hy))
    (fun _ h => by simp [catchScope, functionDecls] at h) hnd (fun _ h => by simp [catchScope, functionDecls] at h)
    (fun _ h => by simp [catchScope, functionDecls] at h) hdw
    ht.flow.vars ht.flow.scope ht.flow.types ht.flow.bounds hthis rfl rfl
  have ht₁ : Typed _ (scopeState s { outer := some env } (catchScope p)) s.envs.size (Γ.extend decls) σ
      (Φ.declare p.names) :=
    ⟨ht.tvars, hen.ok, ht.library.step hen, hflow, ht.closed, hen.closures ht.closures, hwfΓ⟩
  have hd : DeclaredIn (scopeState s { outer := some env } (catchScope p)) s.envs.size p.names := by
    refine ⟨_, scopeState_env?_new, fun y hy => ?_⟩
    have hlex : (y, true) ∈ lexicalNames (catchScope p) := by
      rw [lexicalNames_catchScope]; exact List.mem_map.mpr ⟨y, hy, rfl⟩
    simp [scopeRec_lexical (r₀ := { outer := some env }) hnd rfl hlex]
  have hcp : (Γ.extend decls).Covers p.summary := fun y hy => hc.left y hy
  have hcb : (Γ.extend decls).Covers (Stmt.summaries body) := fun y hy => hc.right y hy
  have hinner := Out.bind (sm₁ := p.summary) (sm₂ := Stmt.summaries body) ht₁.store ht₁.env
    (safe_bindPattern (k + 1) (fun j hj => ihe j (by omega)) hfp hb hcp ht₁ (v := v)
      (by rw [Ty.subst_unknown]; trivial) (Value.Valid.of_step hen hvv) MinLen.zero hd)
    (fun W₂ _ s₂ hst₂ ⟨hf₂, _, _⟩ => by
      obtain ⟨Ψ₁, hΨ₁, hf₂'⟩ := hf₂.some_of
      exact Out.mono (inits := []) (inits' := p.names)
        (safe_evalBlock (k := k + 1) ihe ihs hfo (hΨ₁ ▸ hsc) hcb (ht₁.next hst₂ hf₂'))
        (fun _ h => h) (fun h => h) (fun _ h => by cases h) (fun _ _ _ _ h => h))
  have hrv : ∀ y, decls.lookup y = none →
      (scopeRec { outer := some env } s.objs.size (catchScope p)).vars.lookup y = none := by
    intro y hy
    refine scopeRec_none rfl (fun hm' => ?_) (fun hm' => by simp [catchScope, functionDecls] at hm')
    rw [lexicalNames_catchScope] at hm'
    simp only [List.map_map, Function.comp_def, List.map_id'] at hm'
    obtain ⟨vt, hvt, _⟩ := hmemd y hm'
    rw [hvt] at hy; cases hy
  generalize run (bindPattern (k + 1) s.envs.size .init p v >>= fun _ => evalBlock (k + 1) s.envs.size body)
    (scopeState s { outer := some env } (catchScope p)) = r at hinner ⊢
  rcases r with ⟨res, s₃⟩
  cases res with
  | ok c =>
    obtain ⟨W₃, hst, hR⟩ := hinner
    have hb := Step.scope ht.store ht.env hen scopeState_env?_new rfl hst
    rw [← hn]
    exact ⟨W₃, hb.mono (fun _ h => by simpa using h) (fun h => by simpa using h) (fun _ h => h),
      StmtR.exit hfresh ht.store ht.flow scopeState_env?_new rfl rfl hrv hst hb hR⟩
  | error a =>
    cases a with
    | throw v =>
      obtain ⟨W₃, hst, hthv⟩ := hinner
      exact ⟨W₃, (Step.scope ht.store ht.env hen scopeState_env?_new rfl hst).mono
        (fun _ h => by simpa using h) (fun h => by simpa using h) (fun _ h => h), hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact hinner

/-- What a `try` statement does after its block: the finalizer, then the earlier completion. -/
def finRest (k : Nat) (env : EnvLoc) (fin : Option (List Stmt)) (r : Except Value Completion) : M Completion :=
  match fin with
  | none =>
    match r with
    | .ok c => Pure.pure c
    | .error v => throw (.throw v)
  | some fbody => do
    match ← evalBlock k env fbody with
    | .normal =>
      match r with
      | .ok c => Pure.pure c
      | .error v => throw (.throw v)
    | c => Pure.pure c

/-- What a `try` statement does after its block: the handler, if the block threw, then the
finalizer. -/
def handlerRest (k : Nat) (env : EnvLoc) (handler : Option (Option Pattern × List Stmt))
    (fin : Option (List Stmt)) (r : Except Value Completion) : M Completion :=
  match r, handler with
  | .error v, some (param, hbody) => do
    let r ← tryCatch (do let x ← evalCatch k env param hbody v; Pure.pure (Except.ok x)) catchAbort
    finRest k env fin r
  | r, _ => do
    let r ← Pure.pure r
    finRest k env fin r

theorem evalLabeled_try {k : Nat} {env : EnvLoc} {L : List String} {block : List Stmt}
    {handler : Option (Option Pattern × List Stmt)} {fin : Option (List Stmt)} :
    evalLabeled (k + 1) env L (.try block handler fin) =
      tryCatch (do let x ← evalBlock k env block; Pure.pure (Except.ok x)) catchAbort >>=
        handlerRest k env handler fin := by
  simp only [evalLabeled]
  rfl

section fin

variable {Γ : Ctx} {σ : List (String × Ty)} {W : StoreTy} {s : State} {env : EnvLoc}

/-- Without a finalizer, the earlier completion is the statement's. -/
theorem finNone_out {k : Nat} {sm : Summary} {Φ' : Fl} {J : Jumps} {W₂ : StoreTy} {s₂ : State}
    {r : Except Value Completion} (hst : Step W s W₂ s₂ env sm [])
    (hr : TryR (StmtR env Γ σ Φ' J) W₂ r s₂) :
    Out W s env sm [] (StmtR env Γ σ Φ' J) (run (finRest k env none r) s₂) := by
  cases r with
  | ok c => exact ⟨W₂, hst, hr⟩
  | error v => exact ⟨W₂, hst, hr⟩

/-- A statement result survives a later step of code with summary `sf`, its facts weakened by
it. -/
theorem StmtR.after {Φ' : Fl} {J : Jumps} {W₂ W₃ : StoreTy} {s₂ s₃ : State} {sf : Summary} {c : Completion}
    (hs : StoreOK W₂ s₂) (hst : Step W₂ s₂ W₃ s₃ env sf []) (h : StmtR env Γ σ Φ' J W₂ c s₂) :
    StmtR env Γ σ (Φ'.map (·.weaken Γ sf)) (J.mapFlows (·.weaken Γ sf)) W₃ c s₃ := by
  cases c with
  | normal =>
    cases Φ' with
    | none => exact h.elim
    | some Φ' => exact FlowOK.after h hs hst
  | brk l =>
    obtain ⟨Ψ, hm, hf⟩ := h
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, FlowOK.after hf hs hst⟩
  | cont l =>
    obtain ⟨Ψ, hm, hf⟩ := h
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, FlowOK.after hf hs hst⟩
  | ret v => exact ⟨Value.Valid.of_step hst h.1, ValueHasType.mono hst.ext _ h.2⟩

/-- With a finalizer, a normal finalizer passes on the earlier completion and an abrupt one
replaces it. -/
theorem finSome_out {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Φ₀ : Flow} {sbh sm : Summary} {fb : List Stmt} {Φbh Φf : Fl} {Jbh Jf : Jumps}
    {W₂ : StoreTy} {s₂ : State} {r : Except Value Completion}
    (ht : Typed W s env Γ σ Φ₀) (hfo : Stmt.listInFragment fb = true)
    (hsf : HasScope Γ (some (Φ₀.weaken Γ sbh)) fb Φf Jf) (hcf : Γ.Covers (Stmt.summaries fb))
    (hsm : sbh ++ Stmt.summaries fb = sm) (hst : Step W s W₂ s₂ env sbh [])
    (hr : TryR (StmtR env Γ σ Φbh Jbh) W₂ r s₂) :
    Out W s env sm [] (StmtR env Γ σ (bif Φf.isSome then Φbh.map (·.weaken Γ (Stmt.summaries fb)) else none)
        ((bif Φf.isSome then Jbh.mapFlows (·.weaken Γ (Stmt.summaries fb)) else []) ++ Jf))
      (run (finRest k env (some fb) r) s₂) := by
  subst hsm
  have ht₂ : Typed W₂ s₂ env Γ σ (Φ₀.weaken Γ sbh) := ht.next hst (ht.flow.after ht.store hst)
  simp only [finRest]
  refine Out.after ht.store ht.env (hst.mono (fun x hx => by simp [hx]) (fun h => by simp [h]) (fun _ h => h))
    (safe_evalBlock ihe ihs hfo hsf hcf ht₂) (fun x hx => by simp [hx]) (fun h => by simp [h])
    (fun W₃ cf s₃ hst₃ hst₂₃ hRf => ?_)
  cases cf with
  | normal =>
    have hΦf : Φf.isSome = true := by cases Φf <;> simp_all [StmtR, EnvMatches]
    cases r with
    | ok c =>
      refine ⟨W₃, hst₃, ?_⟩
      have := StmtR.after hst.ok hst₂₃ hr
      simp only [hΦf, Bool.cond_true]
      cases c with
      | normal => exact this
      | brk l => obtain ⟨Ψ, hm, hf⟩ := this; exact ⟨Ψ, List.mem_append_left _ hm, hf⟩
      | cont l => obtain ⟨Ψ, hm, hf⟩ := this; exact ⟨Ψ, List.mem_append_left _ hm, hf⟩
      | ret v => exact this
    | error v => exact ⟨W₃, hst₃, Value.Valid.of_step hst₂₃ hr⟩
  | brk l =>
    obtain ⟨Ψ, hm, hf⟩ := hRf
    exact ⟨W₃, hst₃, Ψ, List.mem_append_right _ hm, hf⟩
  | cont l =>
    obtain ⟨Ψ, hm, hf⟩ := hRf
    exact ⟨W₃, hst₃, Ψ, List.mem_append_right _ hm, hf⟩
  | ret v => exact ⟨W₃, hst₃, hRf⟩

end fin

/-- After the block: the handler if the block threw, then whatever follows. -/
theorem handler_out {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W W₁ : StoreTy} {s s₁ : State} {env : EnvLoc}
    {handler : Option (Option Pattern × List Stmt)} {fin : Option (List Stmt)}
    {sb sm : Summary} {Φb Φh : Fl} {Jb Jh : Jumps} {rv : Except Value Completion}
    {R : StoreTy → Completion → State → Prop}
    (hfh : ∀ p hb, handler = some (p, hb) → Pattern.optInFragment p = true ∧ Stmt.listInFragment hb = true)
    (hh : HasHandler Γ (Φ.weaken Γ sb) handler Φh Jh) (hch : Γ.Covers (Stmt.handlerSummary handler))
    (ht : Typed W s env Γ σ Φ) (hst₁ : Step W s W₁ s₁ env sb []) (hR₁ : TryR (StmtR env Γ σ Φb Jb) W₁ rv s₁)
    (ha : ∀ x ∈ (sb ++ Stmt.handlerSummary handler).assigned, x ∈ sm.assigned)
    (hca : (sb ++ Stmt.handlerSummary handler).calls = true → sm.calls = true)
    (hfin : ∀ W₂ r s₂, Step W s W₂ s₂ env (sb ++ Stmt.handlerSummary handler) [] →
      TryR (StmtR env Γ σ (Fl.join Φb Φh) (Jb ++ Jh)) W₂ r s₂ → Out W s env sm [] R (run (finRest k env fin r) s₂)) :
    Out W s env sm [] R (run (handlerRest k env handler fin rv) s₁) := by
  have mono₁ : Step W s W₁ s₁ env (sb ++ Stmt.handlerSummary handler) [] :=
    hst₁.mono (fun x hx => by simp [hx]) (fun h => by simp [h]) (fun _ h => h)
  have plain : ∀ r, rv = r → (∀ v p hb, r = .error v → handler = some (p, hb) → False) →
      Out W s env sm [] R (run (handlerRest k env handler fin r) s₁) := by
    intro r hr hn
    subst hr
    have hpl : handlerRest k env handler fin rv = (do let r ← Pure.pure rv; finRest k env fin r) := by
      cases rv with
      | ok c => simp only [handlerRest]
      | error v =>
        cases handler with
        | none => simp only [handlerRest]
        | some ph => exact absurd (hn v ph.1 ph.2 rfl rfl) id
    rw [hpl, run_bind, run_pure]
    refine hfin W₁ rv s₁ mono₁ ?_
    cases rv with
    | ok c => exact StmtR.join_left hst₁.ok hR₁
    | error _ => exact hR₁
  cases rv with
  | ok c => exact plain _ rfl (fun _ _ _ h => by cases h)
  | error v =>
    cases handler with
    | none => exact plain _ rfl (fun _ _ _ _ h => by cases h)
    | some ph =>
      obtain ⟨p, hb⟩ := ph
      obtain ⟨hp, hfo⟩ := hfh p hb rfl
      have ht₁ : Typed W₁ s₁ env Γ σ (Φ.weaken Γ sb) := ht.next hst₁ (ht.flow.after ht.store hst₁)
      have hch' : Γ.Covers (Pattern.optSummary p ++ Stmt.summaries hb) := by
        simpa only [Stmt.handlerSummary] using hch
      have hcatch : Out W₁ s₁ env (Pattern.optSummary p ++ Stmt.summaries hb) [] (StmtR env Γ σ Φh Jh)
          (run (evalCatch k env p hb v) s₁) := by
        rcases p with _ | q
        · cases hh with
          | noParam hsc =>
          cases k with
          | zero => simp only [evalCatch, run_throw]; trivial
          | succ k =>
            exact (safe_catch (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega)) hfo hsc
              hch'.right ht₁).mono (fun _ h => by simpa [Pattern.optSummary] using h)
              (fun h => by simpa [Pattern.optSummary] using h) (fun _ h => h) (fun _ _ _ _ h => h)
        · cases hh with
          | param hn hm hfresh hbp hsc =>
          simp only [Pattern.optInFragment] at hp
          simp only [Pattern.optSummary] at hch' ⊢
          have hqnd : q.boundNames.Nodup := by
            simpa [Pattern.boundNames_eq] using hn ▸ fresh_nodup hfresh
          match k with
          | 0 => simp only [evalCatch, run_throw]; trivial
          | 1 => rw [run_catchParam hqnd]; simp only [bindPattern, run_bind, run_throw]; trivial
          | k + 2 =>
            exact safe_catchParam (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega)) hp hfo hn hm hfresh
              hbp hsc hch' ht₁ hR₁
      have ha' : ∀ x ∈ (sb ++ (Pattern.optSummary p ++ Stmt.summaries hb)).assigned,
          x ∈ (sb ++ Stmt.handlerSummary (some (p, hb))).assigned := by
        intro x hx
        simpa only [Stmt.handlerSummary] using hx
      have hc' : (sb ++ (Pattern.optSummary p ++ Stmt.summaries hb)).calls = true →
          (sb ++ Stmt.handlerSummary (some (p, hb))).calls = true := by
        intro h
        simpa only [Stmt.handlerSummary] using h
      simp only [handlerRest]
      refine Out.after ht.store ht.env (mono₁.mono ha hca (fun _ h => h)) (Out.catchThrow hcatch)
        (fun x hx => ha x (ha' x (by simp only [Summary.append_assigned, List.mem_append] at hx ⊢; exact .inr hx)))
        (fun h => hca (hc' (by simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢; exact .inr h)))
        (fun W₂ rv₂ s₂ _ hst₂ hR₂ => ?_)
      refine hfin W₂ rv₂ s₂ ((Step.trans ht.store ht.env hst₁ hst₂).mono ha' hc' (fun _ h => h)) ?_
      cases rv₂ with
      | ok c => exact StmtR.join_right hst₂.ok hR₂
      | error _ => exact hR₂

/-- `try` statements of the fragment are safe with fuel `k + 1`. -/
theorem safe_try {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {L : List String} {block : List Stmt}
    {handler : Option (Option Pattern × List Stmt)} {fin : Option (List Stmt)} {Φ' : Fl} {J : Jumps}
    {W : StoreTy} {s : State} {env : EnvLoc}
    (hfb : Stmt.listInFragment block = true)
    (hfh : ∀ p hb, handler = some (p, hb) → Pattern.optInFragment p = true ∧ Stmt.listInFragment hb = true)
    (hff : ∀ fb, fin = some fb → Stmt.listInFragment fb = true)
    (hd : HasStmt Γ (some Φ) L (.try block handler fin) Φ' J)
    (hc : Γ.Covers (Stmt.try block handler fin).summary) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.try block handler fin).summary [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.try block handler fin)) s) := by
  rw [evalLabeled_try]
  simp only [Stmt.summary] at hc ⊢
  have hcb : Γ.Covers (Stmt.summaries block) := hc.left.left
  have hch : Γ.Covers (Stmt.handlerSummary handler) := hc.left.right
  cases hd with
  | tryCatch hsb hh =>
    refine Out.bind_wide (Out.catchThrow (safe_evalBlock ihe ihs hfb hsb hcb ht))
      (fun x hx => by simp [hx]) (fun h => by simp [h]) (fun W₁ rv s₁ hst₁ hR₁ => ?_)
    exact handler_out ihe ihs hfh hh hch ht hst₁ hR₁ (fun x hx => by
        simp only [Summary.append_assigned, List.mem_append] at hx ⊢
        rcases hx with h | h <;> simp [h])
      (fun h => by
        simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
        rcases h with h | h <;> simp [h]) (fun W₂ r s₂ hst₂ hr => finNone_out
        (hst₂.mono (fun x hx => by simpa [Stmt.optSummaries] using hx)
          (fun h => by simpa [Stmt.optSummaries] using h) (fun _ h => h)) hr)
  | tryFinally hsb hh hsf =>
    refine Out.bind_wide (Out.catchThrow (safe_evalBlock ihe ihs hfb hsb hcb ht))
      (fun x hx => by simp [hx]) (fun h => by simp [h]) (fun W₁ rv s₁ hst₁ hR₁ => ?_)
    exact handler_out ihe ihs hfh hh hch ht hst₁ hR₁ (fun x hx => by
        simp only [Summary.append_assigned, List.mem_append] at hx ⊢
        rcases hx with h | h <;> simp [h])
      (fun h => by
        simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢
        rcases h with h | h <;> simp [h]) (fun W₂ r s₂ hst₂ hr => finSome_out ihe ihs ht (hff _ rfl) hsf
        (by simpa [Stmt.optSummaries] using hc.right) (by simp [Stmt.optSummaries]) hst₂ hr)

end JS.Types
