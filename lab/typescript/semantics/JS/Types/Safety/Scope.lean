import JS.Types.Safety.Instantiate
import JS.Types.Safety.Stmts

/-!
# Block statements

A block of the fragment declares its `let` and `const` names and its function declarations in a
new record and runs its statements there; its outcome, seen from the enclosing environment, drops
the names.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

theorem map_pair_eq {α β γ : Type} (f : α → β) (g : α → γ) :
    ∀ (a : List α) (b : List (β × γ)), a.map f = b.map (·.1) → a.map g = b.map (·.2) →
      a.map (fun x => (f x, g x)) = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, (y, z) :: b, h₁, h₂ => by
    simp only [List.map_cons, List.cons.injEq] at h₁ h₂ ⊢
    exact ⟨by rw [h₁.1, h₂.1], map_pair_eq f g a b h₁.2 h₂.2⟩

theorem lookup_isSome_of_mem {β : Type} : ∀ {l : List (String × β)} {x : String},
    x ∈ l.map (·.1) → (l.lookup x).isSome = true
  | [], _, h => by simp at h
  | (y, b) :: l, x, h => by
    simp only [List.lookup_cons]
    split
    · rfl
    · rename_i hne
      simp only [List.map_cons, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hne
      · exact lookup_isSome_of_mem h

/-- A scope's names are its lexical declarations and its function declarations. -/
theorem scopeNames_perm : ∀ {body : List Stmt}, Stmt.listInFragment body = true →
    (scopeNames body).Perm (lexicalNames body ++ (functionDecls body).map fun p => (p.1, false))
  | [], _ => List.Perm.refl _
  | st :: body, h => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    have ih := scopeNames_perm h.2
    have hcons : scopeNames (st :: body) = scopeNames [st] ++ scopeNames body := by
      simp [scopeNames]
    have hfcons : functionDecls (st :: body) = functionDecls [st] ++ functionDecls body := by
      cases st <;> simp [functionDecls]
    rw [hcons, lexicalNames_cons, hfcons]
    have h₁ := h.1
    cases st with
    | decl kind ds =>
      cases kind with
      | var => simp [Stmt.inFragment] at h₁
      | _ =>
        simp only [lexicalNames, scopeNames, functionDecls, names_ident ds, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.filterMap_cons, List.filterMap_nil, List.nil_append,
          List.append_assoc]
        exact ih.append_left _
    | funDecl x f =>
      simp only [lexicalNames, scopeNames, functionDecls, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filterMap_cons, List.filterMap_nil, List.nil_append, List.map_cons,
        List.cons_append]
      exact (ih.cons _).trans List.perm_middle.symm
    | _ =>
      simp only [lexicalNames, scopeNames, functionDecls, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filterMap_cons, List.filterMap_nil, List.nil_append]
      first | exact ih | simp [Stmt.inFragment] at h₁

theorem functionDecls_mem {body : List Stmt} {p : String × Function} (h : p ∈ functionDecls body) :
    Stmt.funDecl p.1 p.2 ∈ body := by
  simp only [functionDecls, List.mem_filterMap] at h
  obtain ⟨st, hst, he⟩ := h
  cases st <;> simp at he
  subst he
  exact hst

theorem listInFragment_mem : ∀ {body : List Stmt}, Stmt.listInFragment body = true →
    ∀ st ∈ body, st.inFragment = true
  | [], _, _, h => by cases h
  | st :: body, h, st', hm => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact listInFragment_mem h.2 st' hm

theorem covers_mem {Γ : Ctx} : ∀ {body : List Stmt}, Γ.Covers (Stmt.summaries body) →
    ∀ st ∈ body, Γ.Covers st.summary
  | [], _, _, h => by cases h
  | st :: body, h, st', hm => by
    simp only [Stmt.summaries] at h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.left
    · exact covers_mem h.right st' hm

theorem functionDecls_fragment {body : List Stmt} (hfo : Stmt.listInFragment body = true)
    {p : String × Function} (h : p ∈ functionDecls body) :
    Logic.IsNormalFunction p.2 ∧ p.2.inFragment = true := by
  have hs := listInFragment_mem hfo _ (functionDecls_mem h)
  rcases p with ⟨x, ⟨nm, ps, r, b, k⟩⟩
  cases k <;> simp [Stmt.inFragment] at hs
  exact ⟨⟨_, _, _, _, rfl⟩, hs⟩

theorem covers_functionDecls {Γ : Ctx} {body : List Stmt} (hc : Γ.Covers (Stmt.summaries body))
    {p : String × Function} (h : p ∈ functionDecls body) : Γ.Covers p.2.summary.closure := by
  have := covers_mem hc _ (functionDecls_mem h)
  simpa [Stmt.summary] using this

/-- A block runs its statements in the record that instantiating its declarations creates. -/
theorem run_block {n : Nat} {env : EnvLoc} {L : List String} {body : List Stmt} {s : State}
    (hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup)
    (hnorm : ∀ p ∈ functionDecls body, Logic.IsNormalFunction p.2) :
    run (evalLabeled (n + 1) env L (.block body)) s =
      run (evalStmts n s.envs.size body) (scopeState s { outer := some env } body) := by
  simp only [evalLabeled]
  rw [run_bind, Logic.run_allocEnv]
  dsimp only
  rw [run_bind, run_instantiate (fun _ _ => rfl) hnd hnorm]

section scope

variable {W : StoreTy} {s : State} {env : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow}

/-- A scope's result, seen from the enclosing environment. -/
theorem StmtR.exit {decls : List (String × VarTy)} {Ψ : Fl} {J : Jumps} {W₁ W₃ : StoreTy}
    {s₁ s₃ : State} {r : EnvRec} {sm : Summary} {inits : List String} {c : Completion}
    (hfresh : Γ.fresh (decls.map (·.1)) = true) (hs : StoreOK W s) (h0 : FlowOK W s env Γ σ Φ)
    (hn₁ : s₁.env? s.envs.size = some r) (hro : r.outer = some env) (hrt : r.thisBinding = none)
    (hrv : ∀ x, decls.lookup x = none → r.vars.lookup x = none)
    (hst₀ : Step W₁ s₁ W₃ s₃ s.envs.size sm inits)
    (hst : Step W s W₃ s₃ env sm [])
    (hR : StmtR s.envs.size (Γ.extend decls) σ Ψ J W₃ c s₃) :
    StmtR env Γ σ (Ψ.map (·.drop (decls.map (·.1)))) (J.mapFlows (·.drop (decls.map (·.1)))) W₃ c s₃ := by
  obtain ⟨e', he', ho, hthis, _, hmut, _⟩ := hst₀.preserves.envs _ _ hn₁
  have hnames : ∀ x, decls.lookup x = none → e'.vars.lookup x = none := by
    intro x hx
    have := hmut x
    rw [hrv x hx, Option.map_none] at this
    cases h : e'.vars.lookup x with
    | none => rfl
    | some _ => rw [h] at this; cases this
  have hexit : ∀ Ψ', FlowOK W₃ s₃ s.envs.size (Γ.extend decls) σ Ψ' →
      FlowOK W₃ s₃ env Γ σ (Ψ'.drop (decls.map (·.1))) := fun Ψ' h =>
    FlowOK.exit he' (by rw [ho]; exact hro) (by rw [hthis]; exact hrt) (fun x hx => hnames x (fresh_lookup hfresh hx))
      hfresh h h0 hs
      hst.preserves hst.ext hst.newEnvs
  cases c with
  | normal =>
    cases Ψ with
    | none => exact hR.elim
    | some Ψ => exact hexit Ψ hR
  | brk l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | cont l =>
    obtain ⟨Ψ', hm, hf⟩ := hR
    exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, hexit Ψ' hf⟩
  | ret v => exact hR

end scope

/-- Blocks of the fragment are safe with fuel `k + 1`. -/
theorem safe_block {k : Nat} (ihe : ∀ j ≤ k, ExprSafe FragmentExpr j) (ihs : ∀ j ≤ k, StmtSafe FragmentStmt j)
    {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {L : List String} {body : List Stmt} {Φ' : Fl}
    {J : Jumps} {W : StoreTy} {s : State} {env : EnvLoc}
    (hfo : Stmt.listInFragment body = true) (hsc : HasScope Γ (some Φ) body Φ' J)
    (hc : Γ.Covers (Stmt.summaries body)) (ht : Typed W s env Γ σ Φ) :
    Out W s env (Stmt.summaries body) [] (StmtR env Γ σ Φ' J)
      (run (evalLabeled (k + 1) env L (.block body)) s) := by
  cases hsc with
  | @mk _ Φend _ _ _ decls hn hm hfresh hdw hfun hbody =>
  have hndd := fresh_nodup hfresh
  have hpairs := map_pair_eq _ _ decls _ hn hm
  have hperm := scopeNames_perm hfo
  have hmem : ∀ x m, (x, m) ∈ scopeNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m := by
    intro x m h
    rw [← hpairs] at h
    obtain ⟨⟨y, vt⟩, hy, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨vt, nodup_mem_lookup hndd hy, rfl⟩
  have hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup := by
    have h1 : (scopeNames body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
    have h2 := (hperm.map (·.1)).nodup_iff.mp (h1 ▸ hndd)
    simpa [Function.comp_def] using h2
  have hlex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m :=
    fun x m h => hmem x m (hperm.mem_iff.mpr (List.mem_append_left _ h))
  have hdecl : ∀ x vt, decls.lookup x = some vt →
      x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1) := by
    intro x vt hx
    have hsn : (x, vt.mutable) ∈ scopeNames body := by
      rw [← hpairs]; exact List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩
    rcases List.mem_append.mp (hperm.mem_iff.mp hsn) with h | h
    · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
    · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      exact .inr (List.mem_map.mpr ⟨p, hp, he.1⟩)
  have hfd : ∀ p ∈ functionDecls body, ∃ vt, decls.lookup p.1 = some vt ∧
      HasFunction (Γ.extend decls) p.2 vt.ty := by
    intro p hp
    obtain ⟨vt, hvt, _⟩ := hmem p.1 false
      (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
    exact ⟨vt, hvt, hfun p.1 p.2 vt (functionDecls_mem hp) (by rw [Ctx.extend_lookup, hvt]; rfl)⟩
  have hnorm := fun p hp => functionDecls_fragment hfo (p := p) hp
  rw [run_block hnd (fun p hp => (hnorm p hp).1)]
  obtain ⟨e₀, he₀⟩ := ht.env
  have hwf₀ : Logic.EnvWF s s.envs.size { outer := some env } :=
    ⟨fun o ho => by cases ho; exact Logic.lt_of_env? he₀, fun _ h => by simp at h, fun _ h => by cases h⟩
  have hthis : ∃ v, ThisIs (s.pushEnv (scopeRec { outer := some env } s.objs.size body)) s.envs.size v ∧
      ValueHasType W v (Γ.this.subst σ) := by
    obtain ⟨v, hv, hvt⟩ := ht.flow.this
    exact ⟨v, .outer pushEnv_env?_new rfl rfl ((Preserves.pushEnv (W := W)).this hv), hvt⟩
  obtain ⟨hen, hflow⟩ := scope_entry (r₀ := { outer := some env }) (Ψ := (Φ.declare ((lexicalNames body).map
      (·.1))).capture (Stmt.summaries (body.filter (· matches .funDecl ..))).inner)
    ht.store ht.library ht.env rfl rfl rfl rfl hwf₀ ht.tvars ht.closed (ht.wf.extend hdw (fresh_arguments hfresh))
    hfresh hlex hdecl hfd hnd hnorm (fun p hp => covers_functionDecls hc hp) hdw ht.flow.vars ht.flow.scope
    ht.flow.types ht.flow.bounds hthis rfl rfl
  have hd : DeclaredIn (scopeState s { outer := some env } body) s.envs.size (lexNames body) := by
    refine ⟨_, scopeState_env?_new, fun x hx => ?_⟩
    obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hx
    simp [scopeRec_lexical (r₀ := { outer := some env }) hnd rfl hxm]
  have ho := safe_stmts (n := k) ihe ihs (Nat.le_succ k) hfo hbody hc hd
    ⟨ht.tvars, hen.ok, ht.library.step hen, hflow, ht.closed,
      hen.closures ht.closures, ht.wf.extend hdw (fresh_arguments hfresh)⟩
  have hrv : ∀ x, decls.lookup x = none → (scopeRec { outer := some env } s.objs.size body).vars.lookup x = none := by
    intro x hx
    refine scopeRec_none rfl (fun hm' => ?_) (fun hm' => ?_)
    · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hm'
      obtain ⟨vt, hvt, _⟩ := hlex x' m hxm
      rw [hx] at hvt; cases hvt
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm'
      obtain ⟨vt, hvt, _⟩ := hfd p hp
      rw [hx] at hvt; cases hvt
  generalize run (evalStmts k s.envs.size body) (scopeState s { outer := some env } body) = r at ho ⊢
  rcases r with ⟨res, s₃⟩
  cases res with
  | ok c =>
    obtain ⟨W₃, hst, hR⟩ := ho
    have hb := Step.scope ht.store ht.env hen scopeState_env?_new rfl hst
    exact ⟨W₃, hb, StmtR.exit hfresh ht.store ht.flow scopeState_env?_new rfl rfl hrv hst hb hR.1⟩
  | error a =>
    cases a with
    | throw v =>
      obtain ⟨W₃, hst, hthv⟩ := ho
      exact ⟨W₃, Step.scope ht.store ht.env hen scopeState_env?_new rfl hst, hthv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported _ => exact ho

end JS.Types
