import JS.Types.Safety.Call
import JS.Types.Safety.Params
import JS.Types.Safety.Try
import JS.Logic.Stmt

/-!
# Calls of closures

A call of a closure of the fragment binds its parameters to the arguments in a new function
environment record, where they are declared, as a typed step; for an ordinary function the record
also binds `arguments`. With parameter expressions the body then runs as a block in a record of
its own. Without them the body's declarations and the closures of its function declarations join
the parameters' record, which enters again in one step: binding such parameters creates no
closures and no records, so the state without the record is typed. The record is typed with the
parameter and declared types under the call's instantiation followed by the closure's
substitution, and the call's outcome follows from the body's.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)

/-- The value of a call whose body completed. -/
def bodyResult : Completion → M Value
  | .ret v => pure v
  | _ => pure .undefined

/-- The record of a call before its parameters are bound: `arguments` for an ordinary function
and the parameters, declared and uninitialized. -/
def paramRec (c : Closure) (l : Loc) (thisV : Value) (base : Loc) (names : List String) : EnvRec :=
  if c.kind matches .arrow then
    { outer := some c.env, thisBinding := none, vars := [] ++ names.map fun x => (x, ⟨none, true⟩) }
  else
    { Logic.callEnv c l thisV with
      vars := [("arguments", ⟨some (.object base), false⟩)] ++ names.map fun x => (x, ⟨none, true⟩) }

/-- The state a call's record is pushed on: with the `arguments` object of an ordinary function. -/
def argState (s : State) (c : Closure) (args : List Value) : State :=
  if c.kind matches .arrow then s else { s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) }

/-- What a call runs once its parameters are bound in its record `n`: with parameter expressions,
the body as a block in a record of its own; without, the body's declarations in `n` and the body. -/
def bodyRun (i : Nat) (n : EnvLoc) (body : List Stmt) (hasExpr : Bool) : M Value :=
  if hasExpr then evalBlock (i + 2) n body >>= bodyResult
  else do instantiateLexical n body; evalStmts (i + 1) n body >>= bodyResult

theorem flatMap_boundNames (params : List Pattern) (rest : Option Pattern) :
    (params ++ rest.toList).flatMap (·.boundNames) = Pattern.listNames params ++ Pattern.restNames rest := by
  rw [List.flatMap_append]
  congr 1
  · induction params with
    | nil => rfl
    | cons p ps ih => simp_all [Pattern.listNames, Pattern.boundNames_eq]
  · cases rest <;> simp [Pattern.restNames, Pattern.boundNames_eq]

/-- A call of a closure of the fragment, at each fuel: out of fuel, or its parameters bound in its
new record and then its body. -/
theorem run_callFunction_closure {s : State} {l : Loc} {o : Obj} {c : Closure} {nm : Option String}
    {params : List Pattern} {rest : Option Pattern} {body : List Stmt} {fk : FunctionKind} {thisV : Value} {args : List Value}
    (ho : s.obj? l = some o) (hk : o.kind = .closure c)
    (hcode : c.code = .function (.mk nm params rest body fk))
    (hck : c.kind = .normal ∨ c.kind = .arrow ∨ c.kind = .method) (hvar : varNames body = [])
    (harg : "arguments" ∉ (Pattern.listNames params ++ Pattern.restNames rest) ++ (lexicalNames body).map Prod.fst ++
      (functionDecls body).map Prod.fst)
    (hnd : ((Pattern.listNames params ++ Pattern.restNames rest)).Nodup) (k : Nat) :
    (∃ s', run (callFunction k (.object l) thisV args) s = (.error .outOfFuel, s')) ∨
    ∃ i, i + 3 ≤ k ∧ run (callFunction k (.object l) thisV args) s =
      run (bindParams i s.envs.size params rest args >>= fun _ =>
        bodyRun i s.envs.size body ((params ++ rest.toList).any (·.containsExpression)))
        ((argState s c args).pushEnv (paramRec c l thisV s.objs.size ((Pattern.listNames params ++ Pattern.restNames rest)))) := by
  have hargs : ((Pattern.listNames params ++ Pattern.restNames rest)).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.1.1
  have hlex : ((lexicalNames body).map Prod.fst).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.1.2
  have hfns : ((functionDecls body).map Prod.fst).contains "arguments" = false := by
    simp only [List.mem_append, not_or] at harg; simpa using harg.2
  cases k with
  | zero => exact .inl ⟨_, rfl⟩
  | succ k =>
  rcases hck with hck | hck | hck
  rotate_left
  · simp only [callFunction, run_bind, Logic.run_getObj ho, hk, hck, Bool.false_eq_true, ↓reduceIte,
      newFunctionEnv, Logic.run_allocEnv]
    let R0 : EnvRec := { outer := some c.env, thisBinding := none }
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push R0 }, ?_⟩
      simp only [evalBody, run_throw]
      rfl
    | succ k =>
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push R0 }, ?_⟩
      simp [evalBody, hck, hcode, instantiateFunction, run_throw]
      rfl
    | succ i =>
    refine .inr ⟨i, by omega, ?_⟩
    simp only [evalBody, hck, hcode, run_bind]
    simp only [instantiateFunction, hcode, hck, flatMap_boundNames, hvar, hargs, hlex, hfns,
      List.contains_append, Bool.false_or, Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.forIn_nil, pure_bind]
    have e3 := Logic.run_forIn_declare s true ((Pattern.listNames params ++ Pattern.restNames rest)) R0 hnd (fun x _ => rfl)
    dsimp only [R0] at e3
    simp only [run_bind, e3]
    have hst : ((argState s c args).pushEnv (paramRec c l thisV s.objs.size ((Pattern.listNames params ++ Pattern.restNames rest)))) =
        { s with envs := s.envs.push { R0 with vars := [] ++ ((Pattern.listNames params ++ Pattern.restNames rest)).map fun x => (x, ⟨none, true⟩) } } := by
      simp [argState, paramRec, hck, R0]
    dsimp only [R0] at hst
    rw [hst]
    generalize run (bindParams i s.envs.size params rest args) _ = r
    rcases r with ⟨r, s'⟩
    rcases r with e | a
    · rfl
    · cases hE : (params ++ rest.toList).any (·.containsExpression)
      · simp only [bodyRun, ↓reduceIte, Bool.false_eq_true, run_bind]
        generalize run (instantiateLexical s.envs.size body) s' = r
        rcases r with ⟨r, s''⟩
        rcases r with e | a
        · rfl
        · generalize run (evalStmts (i + 1) s.envs.size body) s'' = r
          rcases r with ⟨r, s'''⟩
          rcases r with e | a
          · rfl
          · cases a <;> rfl
      · simp only [bodyRun, ↓reduceIte, evalBlock, run_bind, Logic.run_allocEnv]
        generalize run (instantiateLexical _ body) _ = r
        rcases r with ⟨r, s''⟩
        rcases r with e | a
        · rfl
        · simp only [run_pure]
          generalize run (evalStmts (i + 1) _ body) s'' = r
          rcases r with ⟨r, s'''⟩
          rcases r with e | a
          · rfl
          · cases a <;> rfl
  all_goals
    simp only [callFunction, run_bind, Logic.run_getObj ho, hk, hck, Bool.false_eq_true, ↓reduceIte,
      newFunctionEnv, Logic.run_allocEnv]
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push (Logic.callEnv c l thisV) }, ?_⟩
      simp only [evalBody, run_throw]
      rfl
    | succ k =>
    cases k with
    | zero =>
      refine .inl ⟨{ s with envs := s.envs.push (Logic.callEnv c l thisV) }, ?_⟩
      simp [evalBody, hck, hcode, instantiateFunction, run_throw]
      rfl
    | succ i =>
    refine .inr ⟨i, by omega, ?_⟩
    simp only [evalBody, hck, hcode, run_bind]
    simp only [instantiateFunction, hcode, hck, flatMap_boundNames, hvar, hargs, hlex, hfns,
      List.contains_append, Bool.false_or, Bool.not_false, Bool.and_true, Bool.or_true,
      ↓reduceIte, List.forIn_nil, pure_bind]
    let s0 : State := { s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) }
    let A : List (String × Binding) := [("arguments", ⟨some (.object s.objs.size), false⟩)]
    let R1 : EnvRec := { Logic.callEnv c l thisV with vars := A }
    have e1 := Logic.run_createUnmappedArgumentsObject (s := { s with envs := s.envs.push (Logic.callEnv c l thisV) }) args
    have e2 : run (declare s.envs.size "arguments" false (some (.object s.objs.size)))
        { s0 with envs := s0.envs.push (Logic.callEnv c l thisV) } = (.ok ⟨⟩, { s0 with envs := s0.envs.push R1 }) := by
      rw [show s.envs.size = s0.envs.size from rfl, Logic.run_declare (Logic.env?_top (s := s0)) rfl,
        Logic.push_set]
      rfl
    have e3 := Logic.run_forIn_declare s0 true ((Pattern.listNames params ++ Pattern.restNames rest)) R1 hnd (fun x hx => by
      have : (x == "arguments") = false := by
        simpa using (fun e => harg (List.mem_append_left _ (List.mem_append_left _ (e ▸ hx))) : x ≠ "arguments")
      simp [R1, A, List.lookup_cons, this])
    dsimp only [s0, R1, A, Logic.callEnv] at e1 e2 e3
    simp only [run_bind, e1, e2, e3]
    have hst : ((argState s c args).pushEnv (paramRec c l thisV s.objs.size ((Pattern.listNames params ++ Pattern.restNames rest)))) =
        { s0 with envs := s0.envs.push { R1 with vars := A ++ ((Pattern.listNames params ++ Pattern.restNames rest)).map fun x => (x, ⟨none, true⟩) } } := by
      simp [argState, paramRec, hck, s0, R1, A, Logic.callEnv]
    dsimp only [s0, R1, A, Logic.callEnv] at hst
    rw [hst]
    generalize run (bindParams i s.envs.size params rest args) _ = r
    rcases r with ⟨r, s'⟩
    rcases r with e | a
    · rfl
    · cases hE : (params ++ rest.toList).any (·.containsExpression)
      · simp only [bodyRun, ↓reduceIte, Bool.false_eq_true, run_bind]
        generalize run (instantiateLexical s.envs.size body) s' = r
        rcases r with ⟨r, s''⟩
        rcases r with e | a
        · rfl
        · generalize run (evalStmts (i + 1) s.envs.size body) s'' = r
          rcases r with ⟨r, s'''⟩
          rcases r with e | a
          · rfl
          · cases a <;> rfl
      · simp only [bodyRun, ↓reduceIte, evalBlock, run_bind, Logic.run_allocEnv]
        generalize run (instantiateLexical _ body) _ = r
        rcases r with ⟨r, s''⟩
        rcases r with e | a
        · rfl
        · simp only [run_pure]
          generalize run (evalStmts (i + 1) _ body) s'' = r
          rcases r with ⟨r, s'''⟩
          rcases r with e | a
          · rfl
          · cases a <;> rfl

mutual

theorem varNames_stmt_nil : ∀ {st : Stmt}, st.inFragment = true → varNames.stmt st = []
  | .expr _, _ | .empty, _ | .break _, _ | .continue _, _ | .return _, _ | .throw _, _ => by
    simp [varNames.stmt]
  | .decl .let _, _ | .decl .const _, _ | .funDecl _ _, _ => by simp [varNames.stmt]
  | .block body, h => by
    simp only [varNames.stmt]
    exact varNames_nil (by simpa [Stmt.inFragment] using h)
  | .if _ a b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, varNames_stmt_nil h.1.2, List.nil_append]
    cases b with
    | none => rfl
    | some b => exact varNames_stmt_nil (by simpa [Stmt.optInFragment] using h.2)
  | .while _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.2
  | .doWhile b _, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.1
  | .labeled _ b, h => by
    simp only [varNames.stmt]
    exact varNames_stmt_nil (by simpa [Stmt.inFragment] using h)
  | .for none _ _ b, h | .for (some (.expr _)) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, List.nil_append]
    exact varNames_stmt_nil h.2
  | .try block handler fin, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, varNames_nil h.1.1, List.nil_append]
    rcases handler with _ | ⟨_ | _, hb⟩ <;> rcases fin with _ | fb <;>
      simp_all [varNames.handler, varNames.finalizer, Stmt.handlerInFragment, Stmt.finInFragment, varNames_nil]
  | .for (some (.decl .let _)) _ _ b, h | .for (some (.decl .const _)) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt, List.nil_append]
    exact varNames_stmt_nil h.2
  | .forOf (some .let) _ _ b, h | .forOf (some .const) _ _ b, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_stmt_nil h.2
  | .switch _ cases, h => by
    simp only [Stmt.inFragment, Bool.and_eq_true] at h
    simp only [varNames.stmt]
    exact varNames_cases_nil h.2
  | .decl .var _, h | .classDecl _ _, h | .for (some (.decl .var _)) _ _ _, h
  | .forOf none _ _ _, h | .forOf (some .var) _ _ _, h => by simp [Stmt.inFragment] at h

theorem varNames_cases_nil : ∀ {cases : List (Option Expr × List Stmt)}, Stmt.casesInFragment cases = true →
    varNames.cases cases = []
  | [], _ => rfl
  | (_, body) :: cases, h => by
    simp only [Stmt.casesInFragment, Bool.and_eq_true] at h
    simp only [varNames.cases, varNames_nil h.1.1.2, varNames_cases_nil h.2, List.append_nil]

theorem varNames_nil : ∀ {body : List Stmt}, Stmt.listInFragment body = true → varNames body = []
  | [], _ => rfl
  | st :: body, h => by
    simp only [Stmt.listInFragment, Bool.and_eq_true] at h
    simp only [varNames, varNames_stmt_nil h.1, varNames_nil h.2, List.append_nil]

end

section subst

variable {σ σc : List (String × Ty)} {tps : List String} {Γc : Ctx}

/-- A type of the closure's context means the same under the call's substitution. -/
theorem subst_call_outer (hσ : σ.map (·.1) = tps)
    (htps : tps.all (!Γc.tvars.contains ·) = true) {t : Ty} (ht : Γc.wf t = true) :
    t.subst (σ ++ σc) = t.subst σc := by
  apply Ty.subst_congr
  intro a ha
  have hin : a ∈ Γc.tvars := by
    simpa using List.all_eq_true.mp ht a ha
  have hnot : a ∉ tps := by
    intro h
    have := List.all_eq_true.mp htps a h
    simp [hin] at this
  rw [List.lookup_append, lookup_none_of_keys hσ hnot, Option.none_or]

/-- A component of the function type under its own binders, instantiated by the call, is the
component under the call's substitution. -/
theorem subst_call_inner (hσ : σ.map (·.1) = tps) (hcl : Closed σc) (t : Ty) :
    (t.subst (Ty.under σc tps)).subst σ = t.subst (σ ++ σc) := by
  rw [Ty.subst_subst (hcl.under tps)]
  apply Ty.subst_congr
  intro a _
  rw [List.lookup_append, List.lookup_append, Ty.lookup_under]
  by_cases ha : a ∈ tps
  · simp only [ha, ↓reduceIte, Option.none_or]
    have hs := lookup_isSome_of_mem (l := σ) (x := a) (by rw [hσ]; exact ha)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hs
    simp [hu]
  · simp [ha, lookup_none_of_keys hσ ha]

end subst

section entry

/-- The function environment record of a call once instantiated: maybe `arguments`, the
parameters bound to the arguments, and the body's declarations uninitialized. -/
def paramEntry (c : Closure) (A : List (String × Binding)) (names : List String) (tb : Option ThisBinding) :
    EnvRec :=
  { vars := A ++ declared (names.map fun x => (x, true)), outer := some c.env, thisBinding := tb }

/-- The store typing of a call's record: the declared types of the parameters and body
declarations. -/
def entryTy (σ : List (String × Ty)) (ds : List (String × VarTy)) : List (String × Ty) :=
  ds.map fun d => (d.1, d.2.ty.subst σ)

/-- The bindings of a call's record that closures created in the body assign. -/
def entryShared (ia : List String) (ds : List (String × VarTy)) : List String :=
  (ds.filter fun d => d.2.mutable && ia.contains d.1).map (·.1)

theorem lookup_entryTy_mem {σ : List (String × Ty)} {ds : List (String × VarTy)} {x : String} {vt : VarTy}
    (h : ds.lookup x = some vt) : (x, vt.ty.subst σ) ∈ entryTy σ ds := by
  have := lookup_mem h
  exact List.mem_map.mpr ⟨(x, vt), this, rfl⟩

end entry

section callflow

variable {W : StoreTy} {s : State} {c : Closure} {Γc : Ctx} {σc σ : List (String × Ty)}
  {tps : List String} {pdecls decls : List (String × VarTy)} {names : List String}
  {args : List Value} {A : List (String × Binding)} {tb : Option ThisBinding} {recvT res₀ : Ty}
  {ia : List String}

theorem or_eq_none_left {α : Type} {a b : Option α} (h : a.or b = none) : a = none := by
  cases a with
  | none => rfl
  | some _ => simp at h

theorem enter_lookup (x : String) :
    (Γc.enter pdecls tps recvT res₀ ia).lookup x = (pdecls.lookup x).or (Γc.lookup x) := by
  simp only [Ctx.enter, Ctx.lookup, List.lookup_append]

theorem fresh_lookup_none {Γ : Ctx} {xs : List String} (h : Γ.fresh xs = true) {x : String}
    (hx : x ∈ xs) : Γ.lookup x = none ∧ x ≠ "arguments" := by
  unfold Ctx.fresh at h
  have := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 x hx
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq] at this
  exact this

theorem fresh_lookup_none_of_mem {Γ : Ctx} {ds : List (String × VarTy)}
    (h : Γ.fresh (ds.map (·.1)) = true) : ds.lookup "arguments" = none := fresh_arguments h

theorem lookup_none_of_not_mem_keys {β : Type} {l : List (String × β)} {x : String}
    (h : x ∉ l.map (·.1)) : l.lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact h (List.mem_map_of_mem hp)

theorem entryShared_iff {ia : List String} {ds : List (String × VarTy)} (hnd : (ds.map (·.1)).Nodup)
    {x : String} {vt : VarTy} (h : ds.lookup x = some vt) :
    x ∈ entryShared ia ds ↔ vt.mutable = true ∧ x ∈ ia := by
  simp only [entryShared, List.mem_map, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨⟨y, vt'⟩, ⟨hm, hmut, hcw⟩, rfl⟩
    have := nodup_mem_eq_vt hnd (lookup_mem h) hm
    subst this
    exact ⟨hmut, hcw⟩
  · rintro ⟨hmut, hcw⟩
    exact ⟨(x, vt), ⟨lookup_mem h, hmut, hcw⟩, rfl⟩

theorem FlowOK.call {W' : StoreTy} {s' : State} {R : EnvRec}
    (hclo : FlowOK W s c.env Γc σc (entryFlow []))
    (hsh : ∀ y ∈ ia, ∀ l bs t, Resolves s c.env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l)
    (hwf : Γc.WF) (hσ : σ.map (·.1) = tps) (htps : tps.all (!Γc.tvars.contains ·) = true)
    (hpn : pdecls.map (·.1) = names) (hpm : pdecls.all (·.2.mutable) = true)
    (hfp : Γc.fresh names = true)
    (hfd : (Γc.enter pdecls tps recvT res₀ ia).fresh (decls.map (·.1)) = true)
    (hgrow : Grows (s.pushEnv R) s') (hRo : R.outer = some c.env) (hRu : R.unmodelled = [])
    (hRi : R.indirect = []) (himp : ImportsOK W s) (hw : W ≼ W') (hwl : W'.envs s.envs.size = some (entryTy (σ ++ σc) (decls ++ pdecls)))
    (hshl : W'.shared s.envs.size = entryShared ia (decls ++ pdecls))
    (hscope : ∀ y l bs t, Resolves s' c.env y l → W'.envs l = some bs → (y, t) ∈ bs →
      (Γc.lookup y).isSome = true)
    {Ψ Ψp : Flow}
    (hRp : ∀ x ∈ names, ∃ b, R.vars.lookup x = some b ∧ b.mutable = true ∧ ∀ v, b.value = some v → ∀ t,
      Ψp.typeOf (Γc.enter pdecls tps recvT res₀ ia) x = some t → ValueHasType W' v (t.subst (σ ++ σc)))
    (hRd : ∀ x vt, decls.lookup x = some vt → ∃ b, R.vars.lookup x = some b ∧
      (vt.mutable = true → b.mutable = true) ∧ ∀ v, b.value = some v → ValueHasType W' v (vt.ty.subst (σ ++ σc)))
    (hRn : ∀ x, x ∉ names → decls.lookup x = none → x ≠ "arguments" → R.vars.lookup x = none)
    (htys : ∀ p ∈ Ψp.types, p.1 ∈ names) (hbds : Ψp.bounds = [])
    (hty : Ψ.types = Ψp.types) (hbd : Ψ.bounds = Ψp.bounds)
    (hthis : ∃ v, ThisIs s' s.envs.size v ∧
      ValueHasType W' v ((Γc.enter pdecls tps recvT res₀ ia).this.subst (σ ++ σc))) :
    FlowOK W' s' s.envs.size ((Γc.enter pdecls tps recvT res₀ ia).extend decls) (σ ++ σc) Ψ := by
  let Γ' := Γc.enter pdecls tps recvT res₀ ia
  have hn₀ : (s.pushEnv R).env? s.envs.size = some R := pushEnv_env?_new
  have hn : s'.env? s.envs.size = some R := (hgrow.envs _).trans hn₀
  -- names of the parameters and of the body's declarations
  have hpar : ∀ x, x ∈ names → Γc.lookup x = none ∧ x ≠ "arguments" := fun x hx => fresh_lookup_none hfp hx
  have hdec : ∀ x, x ∈ decls.map (·.1) → Γ'.lookup x = none ∧ x ≠ "arguments" :=
    fun x hx => fresh_lookup_none hfd hx
  have hlook : ∀ x, ((Γc.enter pdecls tps recvT res₀ ia).extend decls).lookup x =
      (decls.lookup x).or ((pdecls.lookup x).or (Γc.lookup x)) := by
    intro x; rw [Ctx.extend_lookup, enter_lookup]
  have hpnd : names.Nodup := hpn ▸ fresh_nodup (decls := pdecls) (hpn ▸ hfp)
  have hdnd : (decls.map (·.1)).Nodup := fresh_nodup hfd
  have hdsnd : ((decls ++ pdecls).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append, hpn]
    refine ⟨hdnd, hpnd, fun a ha b hb hab => ?_⟩
    subst hab
    have := (hdec a ha).1
    rw [enter_lookup] at this
    have hp : (pdecls.lookup a).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hb)
    rw [or_eq_none_left this] at hp; cases hp
  have hparam_none : ∀ x, pdecls.lookup x = none → x ∉ names := by
    intro x hx hm
    have : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hm)
    rw [hx] at this; cases this
  have hdecl_none : ∀ x, decls.lookup x = none → x ∉ decls.map (·.1) := by
    intro x hx hm
    have : (decls.lookup x).isSome = true := lookup_isSome_of_mem hm
    rw [hx] at this; cases this
  have hlocals : ((Γc.enter pdecls tps recvT res₀ ia).extend decls).locals =
      decls.map (·.1) ++ pdecls.map (·.1) := rfl
  have hcw : ((Γc.enter pdecls tps recvT res₀ ia).extend decls).closureWritten = ia := rfl
  refine FlowOK.congr (Φ := Ψp) ?_ hty hbd
  refine ⟨fun x vt hx => ?_, fun y l bs' t hr hwl' hm => ?_, fun x t hx => ?_, fun i a hi => ?_, ?_⟩
  · rw [hlook] at hx
    cases hd : decls.lookup x with
    | some vt' =>
      rw [hd, Option.some_or] at hx
      cases hx
      have hxd : x ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hd)
      obtain ⟨hΓ', harg⟩ := hdec x hxd
      have hxn : x ∉ names := by
        intro hm
        rw [enter_lookup] at hΓ'
        have : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hm)
        rw [or_eq_none_left hΓ'] at this; cases this
      obtain ⟨b, hRx, hbm, hbv⟩ := hRd x vt hd
      have hds : (decls ++ pdecls).lookup x = some vt := by rw [List.lookup_append, hd]; rfl
      refine ⟨s.envs.size, b, _, ⟨.here hn (by rw [hRx]; rfl), R, hn, hRx⟩, hwl,
        lookup_entryTy_mem hds, hbm, fun v hv t ht => ?_, fun hst hsh => ?_, fun hm hc => ?_⟩
      · have hnt : Ψp.types.lookup x = none := by
          apply lookup_none_of_not_mem_keys
          intro hmem
          obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
          exact hxn (htys p hp')
        simp only [Flow.typeOf, hnt, hlook, hd, Option.some_or, Option.map_some, Option.some.injEq] at ht
        subst ht
        exact hbv v (bindingValue_own hn hRi ▸ hv)
      · rw [hshl, entryShared_iff hdsnd hds] at hsh
        unfold Ctx.stable at hst
        rw [hlook, hd, Option.some_or, hlocals, hcw] at hst
        simp [hsh.1, hsh.2, hxd] at hst
      · rw [hshl, entryShared_iff hdsnd hds]; exact ⟨hm, hcw ▸ hc⟩
    | none =>
      rw [hd, Option.none_or] at hx
      cases hp : pdecls.lookup x with
      | some vt' =>
        rw [hp, Option.some_or] at hx
        cases hx
        have hxn : x ∈ names := hpn ▸ List.mem_map_of_mem (f := (·.1)) (lookup_mem hp)
        obtain ⟨_, harg⟩ := hpar x hxn
        obtain ⟨b, hRx, hbm, hbv⟩ := hRp x hxn
        have hds : (decls ++ pdecls).lookup x = some vt := by
          rw [List.lookup_append, hd, Option.none_or, hp]
        have hmut : vt.mutable = true := by
          have := List.all_eq_true.mp hpm _ (lookup_mem hp)
          simpa using this
        have hΓ' : (Γc.enter pdecls tps recvT res₀ ia).lookup x = some vt := by
          rw [enter_lookup, hp, Option.some_or]
        refine ⟨s.envs.size, b, _, ⟨.here hn (by rw [hRx]; rfl), R, hn, hRx⟩, hwl,
          lookup_entryTy_mem hds, fun _ => hbm, fun v hv t ht => ?_, fun hst hsh => ?_, fun hm hc => ?_⟩
        · have ht' : Ψp.typeOf (Γc.enter pdecls tps recvT res₀ ia) x = some t := by
            unfold Flow.typeOf at ht ⊢
            split at ht
            · exact ht
            · rw [hlook, hd, Option.none_or] at ht; rw [enter_lookup]; exact ht
          exact hbv v (bindingValue_own hn hRi ▸ hv) t ht'
        · rw [hshl, entryShared_iff hdsnd hds] at hsh
          unfold Ctx.stable at hst
          rw [hlook, hd, Option.none_or, hp, Option.some_or, hlocals, hcw] at hst
          have : x ∈ pdecls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hp)
          simp [hsh.1, hsh.2, this] at hst
        · rw [hshl, entryShared_iff hdsnd hds]; exact ⟨hm, hcw ▸ hc⟩
      | none =>
        rw [hp, Option.none_or] at hx
        have harg : x ≠ "arguments" := by
          rintro rfl; rw [hwf.2.2] at hx; cases hx
        have hxn := hparam_none x hp
        have hRx : R.vars.lookup x = none := hRn x hxn hd harg
        obtain ⟨l, b, bs, hb, hwlo, hm, hmut, hval, hst, hsh'⟩ := hclo.vars x vt hx
        have hty₀ : vt.ty.subst (σ ++ σc) = vt.ty.subst σc :=
          subst_call_outer hσ htps (hwf.1 x vt hx)
        obtain ⟨hwl₁, hsh₁⟩ := hw.2 l bs hwlo
        refine ⟨l, b, bs, hgrow.binding (hb.pushEnv.outer_rec hn₀ hRx hRu hRo), hwl₁, hty₀ ▸ hm, hmut,
          fun v hv t ht => ?_, fun hstab => ?_, fun hmu hc => ?_⟩
        · have hnt : Ψp.types.lookup x = none := by
            apply lookup_none_of_not_mem_keys
            intro hmem
            obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hmem
            exact hxn (htys p hp')
          simp only [Flow.typeOf, hnt, hlook, hd, hp, hx, Option.none_or, Option.map_some,
            Option.some.injEq] at ht
          subst ht
          have := hval v (himp.bindingValue_old (fun l h => (hgrow.envs l).trans (pushEnv_env?_old h)) hwlo ▸ hv)
            vt.ty (by simp [entryFlow, Flow.typeOf, hx])
          rw [hty₀]
          exact ValueHasType.mono hw _ this
        · rw [hsh₁]
          apply hst
          unfold Ctx.stable at hstab ⊢
          rw [hlook, hd, hp, Option.none_or, Option.none_or, hx] at hstab
          rw [hx]
          have hloc : x ∉ decls.map (·.1) ++ pdecls.map (·.1) := by
            rw [List.mem_append, not_or]; exact ⟨hdecl_none x hd, hpn ▸ hxn⟩
          rw [hlocals] at hstab
          simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, List.contains_iff_mem] at hstab ⊢
          rcases hstab with h | ⟨h, _⟩
          · exact .inl h
          · exact absurd h hloc
        · rw [hsh₁]
          exact hsh x (hcw ▸ hc) l bs _ hb.1 hwlo hm
  · cases hr with
    | here he hx' =>
      cases Option.some.inj (he.symm.trans hn)
      rw [hwl] at hwl'
      cases hwl'
      obtain ⟨⟨y', vt⟩, hmem, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -⟩ := he
      rw [hlook]
      rcases List.mem_append.mp hmem with h | h
      · have := lookup_isSome_of_mem (List.mem_map_of_mem (f := (·.1)) h)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
        simp [hu]
      · have := lookup_isSome_of_mem (List.mem_map_of_mem (f := (·.1)) h)
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
        cases decls.lookup y' <;> simp [hu]
    | outer he hx' hu ho hr' =>
      cases Option.some.inj (he.symm.trans hn)
      rw [hRo] at ho
      cases ho
      have := hscope y l bs' t hr' hwl' hm
      rw [hlook]
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
      cases decls.lookup y <;> cases pdecls.lookup y <;> simp [hu]
  · have hxn := htys (x, t) hx
    rw [hlook]
    have := lookup_isSome_of_mem (l := pdecls) (x := x) (by rw [hpn]; exact hxn)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp this
    cases decls.lookup x <;> simp [hu]
  · rw [hbds] at hi; cases hi
  · exact hthis

end callflow

/-- Entering a call: new objects other than closures and a new record, typed by the record's
declared types; nothing typed changes. -/
theorem Step.call_entry {W : StoreTy} {s sa : State} {r : EnvRec} {bs : List (String × Ty)}
    {sh : List String} {env : EnvLoc} (hs : StoreOK W s) (hg : Grows s sa) (hm : sa.modules = s.modules)
    (hcl : ClosuresFrom s sa) (hok : StoreOK (W.withEnv s.envs.size bs sh) (sa.pushEnv r)) :
    Step W s (W.withEnv s.envs.size bs sh) (sa.pushEnv r) env {} [] where
  ext := hs.withEnv_ext bs sh
  ok := hok
  preserves := by
    have hpa : Preserves W s sa := hg.preserves W hm
    have hpb : Preserves W sa (sa.pushEnv r) := Preserves.pushEnv
    exact hpa.trans (WorldExtends.refl W) (fun _ _ h h' => by rw [h] at h'; cases h') hpb
  assigns := by
    intro l bs' x t e e' _ _ he he'
    have hlt := Logic.lt_of_env? he
    have : (sa.pushEnv r).env? l = s.env? l := by
      rw [pushEnv_env?_old (by rw [hg.envs_size]; exact hlt), hg.envs]
    rw [this, he] at he'
    cases he'
    exact .inl rfl
  newObjs := fun _ _ h h' => by simp only [StoreTy.withEnv] at h; rw [h] at h'; cases h'
  newEnvs := fun l bs' h h' => by
    simp only [StoreTy.withEnv] at h
    split at h
    · rename_i hl; exact Nat.le_of_eq hl.symm
    · rw [h] at h'; cases h'
  closures := fun hf => hcl.fragment hf

/-- A call's record entered with its bindings and the closures of the body's function
declarations, in one step: the state agrees with its typing, and the body's context matches the
record. -/
theorem entry_typed {W : StoreTy} {sa : State} {c : Closure} {Γc : Ctx} {σc σ : List (String × Ty)}
    {tps : List String} {pdecls decls : List (String × VarTy)} {names : List String} {recvT res₀ : Ty}
    {ia : List String} {R : EnvRec} {fds : List (String × Function)} {Ψ Ψp : Flow}
    (hsa : StoreOK W sa) (hl : LibraryOK W sa) (hfc : FragmentClosures sa)
    (hclo : FlowOK W sa c.env Γc σc (entryFlow []))
    (hsh : ∀ y ∈ ia, ∀ l bs t, Resolves sa c.env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l)
    (hwf : Γc.WF) (hσ : σ.map (·.1) = tps) (htps : tps.all (!Γc.tvars.contains ·) = true)
    (hpn : pdecls.map (·.1) = names) (hpm : pdecls.all (·.2.mutable) = true) (hfp : Γc.fresh names = true)
    (hfd : (Γc.enter pdecls tps recvT res₀ ia).fresh (decls.map (·.1)) = true)
    (hwfe : ((Γc.enter pdecls tps recvT res₀ ia).extend decls).WF)
    (htv : (σ ++ σc).map (·.1) = ((Γc.enter pdecls tps recvT res₀ ia).extend decls).tvars)
    (hcl : Closed (σ ++ σc)) (hRo : R.outer = some c.env) (hRu : R.unmodelled = []) (hRi : R.indirect = [])
    (hEwf : Logic.EnvWF sa sa.envs.size R) (hdsnd : ((decls ++ pdecls).map (·.1)).Nodup)
    (hRp : ∀ x ∈ names, ∃ b, (R.vars ++ Logic.functionBindings sa.objs.size fds).lookup x = some b ∧
      b.mutable = true ∧ ∀ v, b.value = some v → ∀ t, Ψp.typeOf (Γc.enter pdecls tps recvT res₀ ia) x = some t →
        ValueHasType (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls)) (σ ++ σc)
          decls fds) v (t.subst (σ ++ σc)))
    (hRd : ∀ x vt, decls.lookup x = some vt → ∃ b, (R.vars ++ Logic.functionBindings sa.objs.size fds).lookup x = some b ∧
      (vt.mutable = true → b.mutable = true) ∧ ∀ v, b.value = some v →
        ValueHasType (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls)) (σ ++ σc)
          decls fds) v (vt.ty.subst (σ ++ σc)))
    (hRn : ∀ x, x ∉ names → decls.lookup x = none → x ≠ "arguments" →
      (R.vars ++ Logic.functionBindings sa.objs.size fds).lookup x = none)
    (hrecp : ∀ x vt, pdecls.lookup x = some vt → ∃ b, (R.vars ++ Logic.functionBindings sa.objs.size fds).lookup x = some b ∧
      ∀ v, b.value = some v → ValueHasType (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls))
        (entryShared ia (decls ++ pdecls)) (σ ++ σc) decls fds) v (vt.ty.subst (σ ++ σc)))
    (htys : ∀ p ∈ Ψp.types, p.1 ∈ names) (hbds : Ψp.bounds = []) (hty : Ψ.types = Ψp.types)
    (hbd : Ψ.bounds = Ψp.bounds)
    (hthis : ∃ v, ThisIs (fnState sa R fds) sa.envs.size v ∧
      ValueHasType W v ((Γc.enter pdecls tps recvT res₀ ia).this.subst (σ ++ σc)))
    (hfd' : ∀ p ∈ fds, ∃ vt, decls.lookup p.1 = some vt ∧
      HasFunction ((Γc.enter pdecls tps recvT res₀ ia).extend decls) p.2 vt.ty ∧
      ((Γc.enter pdecls tps recvT res₀ ia).extend decls).wf vt.ty = true ∧
      ((Γc.enter pdecls tps recvT res₀ ia).extend decls).Covers p.2.summary.closure)
    (hnorm : ∀ p ∈ fds, Logic.IsNormalFunction p.2 ∧ p.2.inFragment = true) :
    Typed (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls)) (σ ++ σc) decls fds)
        (fnState sa R fds) sa.envs.size ((Γc.enter pdecls tps recvT res₀ ia).extend decls) (σ ++ σc) Ψ ∧
      Step W sa (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls)) (σ ++ σc)
        decls fds) (fnState sa R fds) c.env {} [] := by
  have hfree := fnTy_free (bs := entryTy (σ ++ σc) (decls ++ pdecls)) (sh := entryShared ia (decls ++ pdecls)) hsa
  have hscope := (FlowOK.withFns (σ := σ ++ σc) (decls := decls) _ sa.objs.size fds hfree
    (fnState_grows.flowOK (FlowOK.pushEnv (r := { R with vars := R.vars ++ Logic.functionBindings sa.objs.size fds })
      (bs := entryTy (σ ++ σc) (decls ++ pdecls)) (sh := entryShared ia (decls ++ pdecls)) hsa hclo))).scope
  have hflow := FlowOK.call (W' := fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls))
      (σ ++ σc) decls fds) (s' := fnState sa R fds) (R := { R with vars := R.vars ++ Logic.functionBindings sa.objs.size fds })
    (Ψ := Ψ) (Ψp := Ψp) hclo hsh hwf hσ htps hpn hpm hfp hfd fnState_grows hRo hRu (by simpa using hRi) hsa.imports
    (fnTy_ext hsa)
    (by rw [(withFns_envs _ _ _).1]; simp [StoreTy.withEnv]) (by rw [(withFns_envs _ _ _).2]; simp [StoreTy.withEnv])
    hscope hRp hRd hRn htys hbds hty hbd (hthis.elim fun v ⟨hv, ht⟩ => ⟨v, hv, ValueHasType.mono (fnTy_ext hsa) _ ht⟩)
  have hdnd : (decls.map (·.1)).Nodup := (List.nodup_append.mp (by simpa using hdsnd)).1
  have hpnd : (pdecls.map (·.1)).Nodup := (List.nodup_append.mp (by simpa using hdsnd)).2.1
  have hok : StoreOK (fnTy W sa (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared ia (decls ++ pdecls)) (σ ++ σc)
      decls fds) (fnState sa R fds) :=
    fnState_storeOK hsa hl hEwf hRi (by simp only [entryTy, List.map_map]; exact hdsnd) (fun x t hm => ?_) hflow
      hfd' (fun p hp => (hnorm p hp).1) hwfe htv hcl
  rotate_left
  · obtain ⟨⟨y, vt⟩, hm', he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rcases List.mem_append.mp hm' with hd' | hp'
    · have hyd : y ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) hd'
      have hlk : decls.lookup y = some vt := by
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hyd)
        rw [hu, nodup_mem_eq_vt hdnd (lookup_mem hu) hd']
      obtain ⟨b, hb, _, hbv⟩ := hRd y vt hlk
      exact ⟨b, hb, hbv⟩
    · have hyp : y ∈ pdecls.map (·.1) := List.mem_map_of_mem (f := (·.1)) hp'
      have hlk : pdecls.lookup y = some vt := by
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hyp)
        rw [hu, nodup_mem_eq_vt hpnd (lookup_mem hu) hp']
      exact hrecp y vt hlk
  have hstep := Step.fnState_entry (env := c.env) hsa (Grows.refl sa) rfl (ClosuresFrom.refl sa) hok
    (fun p hp => (hnorm p hp).2)
  exact ⟨⟨htv, hok, hl.step hstep, hflow, hcl, hstep.closures hfc, hwfe⟩, hstep⟩

/-- The call's outcome from its body's: the value it returns, or `undefined` when it completes. -/
theorem callOut_bodyResult {W : StoreTy} {s s₀ : State} {env n : EnvLoc} {Γ : Ctx} {σ : List (String × Ty)}
    {Φend : Fl} {sm : Summary} {X : M Completion}
    (hsh : ∀ y ∈ sm.assigned, ∀ l bs t, Resolves s env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l)
    (hend : Φend.isSome = true → sub .undefined Γ.ret = true)
    (h : Out W s env sm [] (StmtR n Γ σ Φend []) (run X s₀)) :
    CallOut W s (Γ.ret.subst σ) (run (X >>= bodyResult) s₀) := by
  rw [run_bind]
  generalize run X s₀ = r at h ⊢
  rcases r with ⟨r, s₃⟩
  rcases r with e | cmp
  · cases e with
    | throw v => obtain ⟨W₃, hst, hv⟩ := h; exact ⟨W₃, CallStep.of_step hst hsh, hv⟩
    | outOfFuel => trivial
    | limit _ => trivial
    | unsupported => exact h
  · obtain ⟨W₃, hst, hR⟩ := h
    cases cmp with
    | ret v => simp only [bodyResult, run_pure]; exact ⟨W₃, CallStep.of_step hst hsh, hR.2, hR.1⟩
    | normal =>
      simp only [bodyResult, run_pure]
      obtain ⟨Φ', hΦ', _⟩ := hR.some_of
      have hu := hend (by rw [hΦ']; rfl)
      refine ⟨W₃, CallStep.of_step hst hsh, ?_, trivial⟩
      exact ValueHasType.of_subtype (s := .undefined) (by simp [ValueHasType])
        (by have := sub_subst σ _ _ hu; simpa using this)
    | brk l => obtain ⟨Ψ, hm, _⟩ := hR; cases hm
    | cont l => obtain ⟨Ψ, hm, _⟩ := hR; cases hm

theorem Closed.append {σ σ' : List (String × Ty)} (h : Closed σ) (h' : Closed σ') : Closed (σ ++ σ') :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

/-- Calls of closures of the fragment are safe with fuel `k` where their bodies are with less. -/
theorem closure_call_safe {k : Nat} (ihe : ∀ j < k, ExprSafe FragmentExpr j)
    (ihs : ∀ j < k, StmtSafe FragmentStmt j) : ClosureCallSafe k := by
  intro W s l F tps recv ps rest res σ thisV args hs hl hfc hd hF hσ hcls ht htv ha hav
  obtain ⟨o, ho, hok⟩ := hs.objs l _ hd
  obtain ⟨-, hok⟩ := hok
  cases hk : o.kind with
  | closure c =>
    rw [hk] at hok
    obtain ⟨f, Γc, F₀, σc, hcode, hkind, hf, hwfc, hwF, hF₀, hσc, hclc, henv, hsh⟩ := hok
    obtain ⟨f', hcode', hfrag⟩ := hfc l o c ho hk
    rw [hcode] at hcode'
    cases hcode'
    rcases f with ⟨nm, params, restPat, body, fk⟩
    simp only [Function.inFragment, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfrag
    obtain ⟨⟨⟨hfk, hpar⟩, hrfr⟩, hbody⟩ := hfrag
    cases hf with
    | mk hlen hrs hk' htps hpn hpm hfp hpw hΓ' hbp hbr hsc hend hia =>
    rename_i Γ' ps₀ Φp rest₀ Φr Φend res₀ tps₀ recv₀ pdecls
    subst hΓ'
    rw [Ty.subst_fn] at hF₀
    rw [← hF₀] at hF
    simp only [Ty.fn.injEq] at hF
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
    obtain ⟨names, hnm⟩ : ∃ names, Pattern.listNames params ++ Pattern.restNames restPat = names := ⟨_, rfl⟩
    rw [hnm] at hpn
    have hpnd : names.Nodup := hpn ▸ fresh_nodup (decls := pdecls) hfp
    have ha' : ArgsHaveTypes W args (ps₀.map (·.subst (σ ++ σc))) (rest₀.map (·.subst (σ ++ σc))) := by
      simp only [List.map_map, Option.map_map] at ha
      have : (ps₀.map ((fun x => x.subst σ) ∘ fun x => x.subst (Ty.under σc tps₀))) =
          ps₀.map (·.subst (σ ++ σc)) :=
        List.map_congr_left fun p _ => subst_call_inner hσ hclc p
      have hr : (rest₀.map ((fun x => x.subst σ) ∘ fun x => x.subst (Ty.under σc tps₀))) =
          rest₀.map (·.subst (σ ++ σc)) := by
        cases rest₀ <;> simp [subst_call_inner hσ hclc]
      rw [this, hr] at ha
      exact ha
    obtain ⟨Ψp, rfl⟩ := BindsParams.reach hbp
    obtain ⟨Ψr, rfl⟩ := BindsRest.reach hbr
    have hsc' := hsc
    generalize hJ0 : ([] : Jumps) = J0 at hsc'
    cases hsc' with
    | @mk _ Φend' J' _ _ decls hd1 hd2 hfd hdw hfun hbs =>
    have hJ' : J' = [] := by
      cases J' with
      | nil => rfl
      | cons _ _ => simp [Jumps.mapFlows] at hJ0
    subst hJ'
    have hdnd : (decls.map (·.1)).Nodup := fresh_nodup hfd
    have hpairs := map_pair_eq _ _ decls _ hd1 hd2
    have hperm := scopeNames_perm hbody
    have hkeys : (scopeNames body).map (·.1) = decls.map (·.1) := by rw [← hpairs]; simp
    have hmem : ∀ x m, (x, m) ∈ scopeNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m := by
      intro x m h
      rw [← hpairs] at h
      obtain ⟨⟨y, vt⟩, hy, he⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨vt, nodup_mem_lookup hdnd hy, rfl⟩
    have hnd : ((lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1)).Nodup := by
      have h2 := (hperm.map (·.1)).nodup_iff.mp (hkeys ▸ hdnd)
      simpa [Function.comp_def] using h2
    have hlex : ∀ x m, (x, m) ∈ lexicalNames body → ∃ vt, decls.lookup x = some vt ∧ vt.mutable = m :=
      fun x m h => hmem x m (hperm.mem_iff.mpr (List.mem_append_left _ h))
    have hindecl : ∀ x, x ∈ (lexicalNames body).map (·.1) ++ (functionDecls body).map (·.1) →
        x ∈ decls.map (·.1) := by
      intro x hx
      rw [← hkeys]
      have : x ∈ (lexicalNames body ++ (functionDecls body).map fun p => (p.1, false)).map (·.1) := by
        simpa [Function.comp_def] using hx
      exact (hperm.map (·.1)).mem_iff.mpr this
    have hdcls : ∀ x vt, decls.lookup x = some vt →
        x ∈ (lexicalNames body).map (·.1) ∨ x ∈ (functionDecls body).map (·.1) := by
      intro x vt hx
      have hsn : (x, vt.mutable) ∈ scopeNames body := by
        rw [← hpairs]; exact List.mem_map.mpr ⟨(x, vt), lookup_mem hx, rfl⟩
      rcases List.mem_append.mp (hperm.mem_iff.mp hsn) with h | h
      · exact .inl (List.mem_map.mpr ⟨_, h, rfl⟩)
      · obtain ⟨p, hp, he⟩ := List.mem_map.mp h
        simp only [Prod.mk.injEq] at he
        exact .inr (List.mem_map.mpr ⟨p, hp, he.1⟩)
    have hnorm := fun p hp => functionDecls_fragment hbody (p := p) hp
    have hdisj : ∀ x ∈ names, x ∉ decls.map (·.1) := by
      intro x hx hxd
      have := (fresh_lookup_none hfd hxd).1
      rw [enter_lookup] at this
      have hp : (pdecls.lookup x).isSome = true := lookup_isSome_of_mem (by rw [hpn]; exact hx)
      rw [or_eq_none_left this] at hp; cases hp
    have harg : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst ++ (functionDecls body).map Prod.fst := by
      rw [List.append_assoc, List.mem_append, not_or]
      exact ⟨fun h => (fresh_lookup_none (hpn ▸ hfp) h).2 rfl,
        fun h => (fresh_lookup_none hfd (hindecl _ h)).2 rfl⟩
    have hck : c.kind = .normal ∨ c.kind = .arrow ∨ c.kind = .method := by
      rw [hkind]; rcases hfk with (rfl | rfl) | rfl <;> simp [closureKindOf, Function.kind]
    rcases run_callFunction_closure (thisV := thisV) (args := args) ho hk hcode hck
      (varNames_nil hbody) (hnm ▸ harg) (hnm ▸ hpnd) k with ⟨s', hrun⟩ | ⟨i, hi, hrun⟩
    · rw [hrun]; trivial
    rw [hrun, hnm]
    rw [subst_call_inner hσ hclc res₀]
    have hcenv : c.env < s.envs.size := by
      have := (hs.cells.objs l o ho).kind
      rw [hk] at this
      exact this.1
    have hclo : FlowOK W s c.env Γc σc (entryFlow []) := henv
    obtain ⟨sa, A, tb, hstate, hg, hgm, hcl, hcells, hA, hthis, hEwf⟩ : ∃ (sa : State)
        (A : List (String × Binding)) (tb : Option ThisBinding),
        (argState s c args).pushEnv (paramRec c l thisV s.objs.size names) =
          fnState sa (paramEntry c A names tb) [] ∧
        Grows s sa ∧ sa.modules = s.modules ∧ ClosuresFrom s sa ∧ Logic.CellsWF sa ∧
        (∀ x, x ≠ "arguments" → A.lookup x = none) ∧
        (∃ v, ThisIs (fnState sa (paramEntry c A names tb) []) s.envs.size v ∧
          ValueHasType W v ((if fk = .arrow then Γc.this else recv₀).subst (σ ++ σc))) ∧
        Logic.EnvWF sa s.envs.size (paramEntry c A names tb) := by
      have hlv : l < s.objs.size := Logic.lt_of_obj? ho
      have hdv : ∀ xb ∈ declared (names.map fun x => (x, true)), ∀ v, xb.2.value = some v → False := by
        intro xb hxb v hv
        simp only [declared, List.map_map, List.mem_map] at hxb
        obtain ⟨_, _, rfl⟩ := hxb
        cases hv
      by_cases hfa : fk = .arrow
      · subst hfa
        have hck' : c.kind = .arrow := by rw [hkind]; rfl
        refine ⟨s, [], none, ?_, Grows.refl s, rfl, fun _ o _ h hk => ⟨o, h, hk⟩, hs.cells,
          fun _ _ => rfl, ?_, ?_⟩
        · simp only [argState, paramRec, hck', paramEntry, fnState_nil, declared, List.map_map]
          simp [Function.comp_def]
        · obtain ⟨v, hv, htv'⟩ := hclo.this
          refine ⟨v, .outer fnState_env?_new rfl rfl (fnState_grows.this ((Preserves.pushEnv (W := W)).this hv)), ?_⟩
          simp only [ite_true]
          rw [subst_call_outer hσ htps hwfc.2.1]
          exact htv'
        · refine ⟨fun o' ho' => ?_, fun xb hxb v hv => (hdv xb (by simpa [paramEntry] using hxb) v hv).elim,
            fun b hb => by cases hb⟩
          simp only [paramEntry, Option.some.injEq] at ho'; subst ho'; exact hcenv
      · have hck' : (c.kind matches .arrow) = false := by rw [hkind]; cases fk <;> simp_all [closureKindOf, Function.kind]
        let tb : ThisBinding := { value := some thisV, functionObject := some l, newTarget := .undefined }
        have hav' := hl.exist s.intrinsics.arrayValues (by simp)
        have htt := hl.exist s.intrinsics.throwTypeError (by simp)
        have hop := hl.objectPrototype_lt
        refine ⟨{ s with objs := s.objs.push (Logic.argumentsObj s.intrinsics args) },
          [("arguments", ⟨some (.object s.objs.size), false⟩)], some tb, ?_, Grows.push s _, rfl,
          ClosuresFrom.push s _ (fun _ h => by simp [Logic.argumentsObj] at h), ?_, ?_, ?_, ?_⟩
        · simp only [argState, paramRec, hck', paramEntry, fnState_nil, declared, List.map_map, Logic.callEnv]
          simp [Function.comp_def, tb]
        · refine hs.cells.pushObj ⟨fun p hp => ?_, fun kp hkp => ?_, trivial⟩
          · simp only [Logic.argumentsObj, Option.some.injEq] at hp; subst hp; lomega
          · simp only [Logic.argumentsObj, List.mem_append, List.mem_cons, List.mem_map,
              List.not_mem_nil, or_false] at hkp
            rcases hkp with (rfl | ⟨⟨v, n⟩, hvn, rfl⟩) | rfl | rfl
            · trivial
            · exact Value.Valid.mono (by simp)
                (hav v (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hvn)))
            · simp only [Property.Valid, Value.Valid, Array.size_push]; lomega
            · simp only [Property.Valid, Value.Valid, Array.size_push]; constructor <;> lomega
        · intro x hx
          have : (x == "arguments") = false := by simpa using hx
          simp [List.lookup_cons, this]
        · refine ⟨thisV, .here fnState_env?_new rfl rfl, ?_⟩
          simp only [hfa, ite_false]
          rw [← subst_call_inner hσ hclc recv₀]
          exact ht
        · refine ⟨fun o' ho' => ?_, fun xb hxb v hv => ?_, fun b hb => ?_⟩
          · simp only [paramEntry, Option.some.injEq] at ho'; subst ho'; exact hcenv
          · simp only [paramEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hxb
            rcases hxb with rfl | hxb
            · cases hv; simp [Value.Valid]
            · exact (hdv xb hxb v hv).elim
          · simp only [paramEntry, Option.some.injEq] at hb
            subst hb
            refine ⟨fun v hv => ?_, fun f hf => ?_, trivial⟩
            · cases hv; exact Value.Valid.mono (by simp) htv
            · cases hf; simp; lomega
    have hsz : sa.envs.size = s.envs.size := hg.envs_size
    rw [hstate, ← hsz]
    rw [← hsz] at hthis hEwf
    have hsa : StoreOK W sa := hg.storeOK hs hcells
    have hlsa : LibraryOK W sa := hl.step (hg.step hs hcells hcl c.env {} [] hgm)
    have hfca : FragmentClosures sa := hcl.fragment hfc
    have hpnd' : (pdecls.map (·.1)).Nodup := hpn ▸ hpnd
    have hwfe : (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
        (Function.mk nm params restPat body fk).summary.innerAssigned).WF := by
      have hsup : ∀ t, Γc.wf t = true → (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm params restPat body fk).summary.innerAssigned).wf t = true := by
        intro t ht
        simp only [Ctx.wf, Ctx.enter, List.all_eq_true, List.contains_iff_mem, List.mem_append] at ht ⊢
        exact fun a ha => .inr (ht a ha)
      refine ⟨fun x vt hx => ?_, ?_, ?_⟩
      · rw [enter_lookup] at hx
        cases hp : pdecls.lookup x with
        | some vt' =>
          rw [hp, Option.some_or] at hx; cases hx
          exact List.all_eq_true.mp hpw _ (lookup_mem hp)
        | none =>
          rw [hp, Option.none_or] at hx
          exact hsup _ (hwfc.1 x vt hx)
      · simp only [Ctx.enter]
        split
        · exact hsup _ hwfc.2.1
        · simp only [Ctx.wf, Ty.freeVars_fn, List.all_eq_true, List.mem_filter, List.mem_append,
            Bool.not_eq_true', List.contains_iff_mem] at hwF ⊢
          intro a ha
          by_cases hat : a ∈ tps₀
          · exact .inl hat
          · refine .inr (hwF a ⟨.inl (.inl (.inl ha)), ?_⟩)
            simpa using hat
      · rw [enter_lookup, (fresh_lookup_none_of_mem hfp)]
        exact hwfc.2.2
    have hclo' : FlowOK W sa c.env Γc σc (entryFlow []) := hg.flowOK hclo
    have hsh' : ∀ y ∈ (Function.mk nm params restPat body fk).summary.innerAssigned,
        ∀ l bs t, Resolves sa c.env y l → W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l := by
      intro y hy l' bs t hr hw hm
      exact hsh y (by simp only [Summary.closure, List.mem_append]; exact .inr hy) l' bs t
        (hg.resolves_back hr) hw hm
    have hlook₁ : ∀ x, ((paramEntry c A names tb).vars ++ Logic.functionBindings sa.objs.size []).lookup x =
        if x = "arguments" then A.lookup x else if x ∈ names then some ⟨none, true⟩ else none := by
      intro x
      simp only [paramEntry, Logic.functionBindings, List.append_nil, List.lookup_append]
      split
      · rename_i hx; subst hx
        have : ("arguments" : String) ∉ names := fun h => (fresh_lookup_none (hpn ▸ hfp) h).2 rfl
        rw [lookup_declared_none (by simpa using this)]
        cases A.lookup "arguments" <;> rfl
      · rename_i hx
        rw [hA x hx, Option.none_or]
        split
        · exact lookup_declared_mem (by simpa [List.map_map, Function.comp_def] using hpnd)
            (List.mem_map.mpr ⟨x, by assumption, rfl⟩)
        · exact lookup_declared_none (by simpa)
    -- the record of the parameters, declared
    obtain ⟨ht₁, hstep₁⟩ := entry_typed (W := W) (sa := sa) (decls := []) (fds := [])
      (R := paramEntry c A names tb) (Ψ := entryFlow names) (Ψp := entryFlow names) hsa hlsa hfca hclo'
      hsh' hwfc hσ htps hpn hpm (hpn ▸ hfp) (by simp [Ctx.fresh]) (by rw [Ctx.extend_nil]; exact hwfe)
      (by simp [Ctx.extend, Ctx.enter, hσ, hσc]) (hcls.append hclc) rfl rfl rfl hEwf (by simpa using hpnd')
      (fun x hx => ⟨⟨none, true⟩, by rw [hlook₁]; simp [(fresh_lookup_none (hpn ▸ hfp) hx).2, hx], rfl,
        fun v hv => by cases hv⟩)
      (fun x vt hx => by cases hx)
      (fun x hxn _ hxa => by rw [hlook₁]; simp [hxa, hxn])
      (fun x vt hx => by
        have hxn : x ∈ names := hpn ▸ List.mem_map_of_mem (f := (·.1)) (lookup_mem hx)
        exact ⟨⟨none, true⟩, by rw [hlook₁]; simp [(fresh_lookup_none (hpn ▸ hfp) hxn).2, hxn],
          fun v hv => by cases hv⟩)
      (fun p hp => by simp [entryFlow] at hp) rfl rfl rfl hthis (fun p hp => by cases hp) (fun p hp => by cases hp)
    rw [Ctx.extend_nil] at ht₁
    have hstep₀ := (Step.trans hs (hclo.this.elim fun _ hv => hv.1.exists_env) (hg.step hs hcells hcl c.env {} [] hgm)
      hstep₁).mono (sm' := {}) (fun _ h => by simp at h) (fun h => by simp at h) (fun _ h => h)
    -- binding the parameters
    have hcovp : (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
        (Function.mk nm params restPat body fk).summary.innerAssigned).Covers ((Pattern.summaries params ++ Pattern.optSummary restPat)) := by
      intro y hy
      show y ∈ (Function.mk nm params restPat body fk).summary.innerAssigned
      simp only [Function.summary, Summary.append_innerAssigned, List.mem_append] at hy ⊢
      exact .inl hy
    have hdecl₁ : DeclaredIn (fnState sa (paramEntry c A names tb) []) sa.envs.size
        (Pattern.listNames params ++ Pattern.restNames restPat) := by
      refine ⟨_, fnState_env?_new, fun x hx => ?_⟩
      rw [hnm] at hx
      rw [hlook₁]; simp [(fresh_lookup_none (hpn ▸ hfp) hx).2, hx]
    have hbind := safe_bindParams (K := i) (fun j hj => ihe j (by omega)) hrfr params ps₀ args i (entryFlow names)
      (some Ψp) (some Ψr) _ _ (Nat.le_refl i) hpar (hpn ▸ hbp) hbr hcovp ht₁ (ArgsHaveTypes.mono hstep₁.ext _ _ _ ha')
      (fun v hv => Value.Valid.of_step hstep₀ (hav v hv)) hdecl₁
    have hshc : ∀ y ∈ ((Pattern.summaries params ++ Pattern.optSummary restPat)).assigned, ∀ l bs t, Resolves s c.env y l →
        W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l := by
      intro y hy l' bs t hr hw hm
      refine hsh y ?_ l' bs t hr hw hm
      simp only [Summary.closure, Function.summary, Summary.append_assigned, List.mem_append] at hy ⊢
      exact .inl (.inl hy)
    have hn₁ := fnState_env?_new (s := sa) (r := paramEntry c A names tb) (fds := [])
    rw [run_bind]
    generalize run (bindParams i sa.envs.size params restPat args) _ = ob at hbind ⊢
    rcases ob with ⟨r, s₂⟩
    rcases r with e | _
    · cases e with
      | throw v =>
        obtain ⟨W₂, hst₂, hv⟩ := hbind
        exact ⟨W₂, CallStep.of_step (Step.within hs (hclo.this.elim fun _ hv => hv.1.exists_env) hstep₀
          (by rw [hsz]; exact Nat.le_refl _) hn₁ rfl hst₂) (fun y hy => hshc y (by simpa using hy)), hv⟩
      | outOfFuel => trivial
      | limit _ => trivial
      | unsupported => exact hbind.elim
    obtain ⟨W₂, hst₂, hf₂, hi₂, hn₂⟩ := hbind
    have ht₂ := ht₁.next hst₂ hf₂
    have henv₀ : ∃ e, s.env? c.env = some e := hclo.this.elim fun _ hv => hv.1.exists_env
    have hle₀ : s.envs.size ≤ sa.envs.size := by rw [hsz]; exact Nat.le_refl _
    have hcovb : (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀
          (Function.mk nm params restPat body fk).summary.innerAssigned).Covers (Stmt.summaries body) := by
      intro y hy
      show y ∈ (Function.mk nm params restPat body fk).summary.innerAssigned
      simp only [Function.summary, Summary.append_innerAssigned, List.mem_append]
      exact .inr hy
    have hshb : ∀ (sm : Summary), (∀ y ∈ sm.assigned, y ∈ ((Pattern.summaries params ++ Pattern.optSummary restPat)).assigned ∨
        y ∈ (Stmt.summaries body).assigned) → ∀ y ∈ sm.assigned, ∀ l bs t, Resolves s c.env y l →
        W.envs l = some bs → (y, t) ∈ bs → y ∈ W.shared l := by
      intro sm hsm y hy l' bs t hr hw hm
      refine hsh y ?_ l' bs t hr hw hm
      simp only [Summary.closure, Function.summary, Summary.append_assigned, List.mem_append]
      rcases hsm y hy with h | h
      · simp only [Summary.append_assigned, List.mem_append] at h
        exact .inl (.inl h)
      · exact .inl (.inr h)
    cases hE : (params ++ restPat.toList).any (·.containsExpression)
    · -- without parameter expressions, the body's declarations join the record
      have hnn := hn₂ (by simpa using hE)
      have hR₂n : ∀ x, x ∉ names → x ≠ "arguments" →
          ((paramEntry c A names tb).vars ++ Logic.functionBindings sa.objs.size []).lookup x = none := by
        intro x hxn hxa; rw [hlook₁]; simp [hxa, hxn]
      obtain ⟨r₂, hr₂, hro₂, htb₂, hru₂, hmut₂, -⟩ := hst₂.preserves.envs _ _ hn₁
      have hsize : s₂.envs.size = s.envs.size + 1 := by
        rw [hnn.2, ← hsz]; simp [fnState]
      have hr₂' : s₂.env? s.envs.size = some r₂ := by rw [← hsz]; exact hr₂
      have hclo₂ : ∀ l' o' c', s₂.obj? l' = some o' → o'.kind = .closure c' → c'.env < s.envs.size := by
        intro l' o' c' ho' hk'
        obtain ⟨o₁, ho₁, hk₁⟩ := hnn.1 l' o' c' ho' hk'
        have hsa₁ : sa.obj? l' = some o₁ := by simpa [fnState, State.obj?, fnObjs] using ho₁
        obtain ⟨o₀, ho₀, hk₀⟩ := hcl l' o₁ c' hsa₁ hk₁
        have := (hs.cells.objs l' o₀ ho₀).kind
        rw [hk₀] at this
        exact this.1
      have hcomp := Step.within hs henv₀ hstep₀ hle₀ hn₁ rfl hst₂
      have hpop := hcomp.pop hs hsize hclo₂
      obtain ⟨sa', hsa'⟩ : ∃ sa', s₂.popEnv = sa' := ⟨_, rfl⟩
      rw [hsa'] at hpop
      have hs₂ : s₂ = sa'.pushEnv r₂ := by rw [← hsa']; exact (popEnv_pushEnv hsize hr₂').symm
      have hn' : sa'.envs.size = sa.envs.size := by rw [← hsa', popEnv_envs_size, hsize, hsz]; rfl
      have hobj' : ∀ l', sa'.obj? l' = s₂.obj? l' := fun l' => by rw [← hsa']; rfl
      -- the record's bindings before the body's declarations
      have hr₂look : ∀ x, x ∉ names → x ≠ "arguments" → r₂.vars.lookup x = none := by
        intro x hxn hxa
        have := hmut₂ x
        rw [hR₂n x hxn hxa] at this
        simpa using this
      have hr₂some : ∀ x ∈ names, (r₂.vars.lookup x).isSome = true := by
        intro x hx
        have := hmut₂ x
        rw [hlook₁] at this
        simp only [(fresh_lookup_none (hpn ▸ hfp) hx).2, hx, ↓reduceIte, Option.map_some] at this
        cases h : r₂.vars.lookup x with
        | none => rw [h] at this; cases this
        | some _ => rfl
      have hr₂mut : ∀ x ∈ names, ∀ b, r₂.vars.lookup x = some b → b.mutable = true := by
        intro x hx b hb
        have := hmut₂ x
        rw [hlook₁, hb] at this
        simp [(fresh_lookup_none (hpn ▸ hfp) hx).2, hx] at this
        exact this
      have hlexfresh : ∀ p ∈ lexicalNames body, r₂.vars.lookup p.1 = none := fun p hp =>
        hr₂look p.1 (fun h => hdisj _ h (hindecl _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
          (fun h => harg (by rw [List.append_assoc, List.mem_append]; exact .inr (List.mem_append_left _
            (h ▸ List.mem_map_of_mem hp))))
      have e4 := Logic.run_forIn_declare_lexical sa' (lexicalNames body) r₂ (List.nodup_append.mp hnd).1 hlexfresh
      have hR4 : ∀ p ∈ functionDecls body, ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }).vars.lookup p.1 = none := by
        intro p hp
        have hpf : p.1 ∈ (functionDecls body).map Prod.fst := List.mem_map_of_mem hp
        simp only [List.lookup_append]
        rw [hr₂look p.1 (fun h => hdisj _ h (hindecl _ (List.mem_append_right _ hpf)))
          (fun h => harg (by rw [List.append_assoc, List.mem_append]; exact .inr (List.mem_append_right _
            (h ▸ hpf)))), Option.none_or]
        exact lookup_declared_none (fun hm => (List.nodup_append.mp hnd).2.2 _ hm _ hpf rfl)
      have e5 := run_fn_loop_push (s := sa') (r := { r₂ with vars := r₂.vars ++ declared (lexicalNames body) }) hR4 (List.nodup_append.mp hnd).2.1
        (fun p hp => (hnorm p hp).1)
      have hrunLex : run (instantiateLexical sa'.envs.size body) (sa'.pushEnv r₂) =
          (.ok ⟨⟩, fnState sa' ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }) (functionDecls body)) := by
        simp only [instantiateLexical, run_bind, State.pushEnv]
        rw [e4]
        dsimp only
        rw [show r₂.vars ++ List.map (fun p => (p.fst, ({ value := none, mutable := p.snd } : Binding)))
          (lexicalNames body) = r₂.vars ++ declared (lexicalNames body) from rfl]
        simp only [State.pushEnv] at e5
        rw [e5]
        rfl
      simp only [bodyRun, Bool.false_eq_true, ↓reduceIte]
      rw [hs₂, ← hn', run_bind, hrunLex]
      dsimp only
      -- the record entered again with the body's declarations
      have hdsnd : ((decls ++ pdecls).map (·.1)).Nodup := by
        rw [List.map_append, List.nodup_append]
        exact ⟨hdnd, hpnd', fun a ha b hb hab => hdisj b (hpn ▸ hb) (hab ▸ ha)⟩
      have hidx : sa'.envs.size = s.envs.size := by rw [hn', hsz]
      have hsa₂ : StoreOK (W₂.dropEnv s.envs.size) sa' := hpop.ok
      have hl₂ : LibraryOK (W₂.dropEnv s.envs.size) sa' := hl.step hpop
      have hfc₂ : FragmentClosures sa' := hpop.closures hfc
      have hobjF : ∀ l d, W₂.objs l = some d → (fnTy (W₂.dropEnv s.envs.size) sa' (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)).objs l = some d := fun l d h => (fnTy_ext hsa₂).1 l d h
      have hclo₂' : FlowOK (W₂.dropEnv s.envs.size) sa' c.env Γc σc (entryFlow []) := by
        have h := hclo.frame hs hpop.ext hpop.ok hpop.preserves hpop.assigns hpop.newEnvs
        refine FlowOK.congr h ?_ ?_
        · unfold Flow.weaken; split <;> simp [Flow.forget, Flow.afterCall, Flow.capture, entryFlow]
        · unfold Flow.weaken; split <;> simp [Flow.forget, Flow.afterCall, Flow.capture, entryFlow]
      have hsh₂ : ∀ y ∈ (Function.mk nm params restPat body fk).summary.innerAssigned, ∀ l bs t, Resolves sa' c.env y l → (W₂.dropEnv s.envs.size).envs l = some bs → (y, t) ∈ bs →
          y ∈ (W₂.dropEnv s.envs.size).shared l := by
        intro y hy l' bs t hr hw hm
        have hr' := hpop.preserves.resolves_back hs hr henv₀
        have hlt : l' < s.envs.size := by
          obtain ⟨e, he⟩ := hr.exists_target
          have := Logic.lt_of_env? he
          rw [hidx] at this
          exact this
        cases hW : W.envs l' with
        | none => exact absurd (hpop.newEnvs l' bs hw hW) (Nat.not_le.mpr hlt)
        | some bs' =>
          obtain ⟨hw', hsh'⟩ := hpop.ext.2 l' bs' hW
          rw [hw] at hw'; cases hw'
          rw [hsh']
          exact hsh y (by simp only [Summary.closure, List.mem_append]; exact .inr hy) l' bs t hr' hW hm
      have hc₂ := hst₂.ok.cells
      have hEwf₂ : Logic.EnvWF sa' sa'.envs.size { r₂ with vars := r₂.vars ++ declared (lexicalNames body) } := by
        have h := hc₂.envs _ _ hr₂
        refine ⟨fun o' ho' => ?_, fun xb hxb v hv => ?_, fun b hb => ?_⟩
        · have : o' = c.env := by
            have h' : r₂.outer = some o' := ho'
            rw [hro₂] at h'
            simpa [paramEntry] using h'.symm
          subst this
          rw [hidx]; exact hcenv
        · rcases List.mem_append.mp hxb with hxb | hxb
          · rw [← hsa']; exact h.vars xb hxb v hv
          · simp only [declared, List.mem_map] at hxb
            obtain ⟨_, _, rfl⟩ := hxb
            cases hv
        · have h' := h.this b hb
          rw [← hsa']
          exact ⟨h'.1, fun f hf => h'.2.1 f hf, h'.2.2⟩
      have hRA₂ : ∀ x, x ∉ names → x ≠ "arguments" → ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }.vars ++ Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x =
          ((declared (lexicalNames body)).lookup x).or ((Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x) := by
        intro x hxn hxa
        simp only [List.lookup_append, hr₂look x hxn hxa, Option.none_or]
      have hRp₂ : ∀ x ∈ names, ∃ b, ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }.vars ++ Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x = some b ∧ b.mutable = true ∧
          ∀ v, b.value = some v → ∀ t, Ψr.typeOf (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned) x = some t → ValueHasType (fnTy (W₂.dropEnv s.envs.size) sa' (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) v (t.subst (σ ++ σc)) := by
        intro x hx
        obtain ⟨vt, hvt⟩ : ∃ vt, pdecls.lookup x = some vt :=
          Option.isSome_iff_exists.mp (lookup_isSome_of_mem (by rw [hpn]; exact hx))
        have hΓx : (Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).lookup x = some vt := by rw [enter_lookup, hvt, Option.some_or]
        obtain ⟨l', b, bs, hb, -, -, -, hval, -, -⟩ := hf₂.vars x vt hΓx
        obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (hr₂some x hx)
        have hl' : l' = sa.envs.size := hb.1.unique (.here hr₂ (by rw [hb₀]; rfl))
        subst hl'
        obtain ⟨e, he, heb⟩ := hb.2
        have hbb : b = b₀ := by
          rw [hr₂] at he
          have := Option.some.inj he
          subst this
          rw [hb₀] at heb
          exact (Option.some.inj heb).symm
        subst hbb
        refine ⟨b, by simp only [List.lookup_append, hb₀, Option.some_or], hr₂mut x hx b hb₀,
          fun v hv t ht => ?_⟩
        exact ValueHasType.mono_objs hobjF _ (hval v (bindingValue_of_value hv) t ht)
      have hfdl : ∀ p ∈ functionDecls body, p.1 ∉ (lexicalNames body).map (·.1) := fun p hp hm =>
        (List.nodup_append.mp hnd).2.2 _ hm _ (List.mem_map_of_mem hp) rfl
      have hcov : ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).extend decls).Covers (Stmt.summaries body) := by
        intro y hy
        show y ∈ (Function.mk nm params restPat body fk).summary.innerAssigned
        simp only [Function.summary, Summary.append_innerAssigned, List.mem_append]
        exact .inr hy
      have hfd' : ∀ p ∈ functionDecls body, ∃ vt, decls.lookup p.1 = some vt ∧
          HasFunction ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).extend decls) p.2 vt.ty ∧ ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).extend decls).wf vt.ty = true ∧
          ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).extend decls).Covers p.2.summary.closure := by
        intro p hp
        obtain ⟨vt, hvt, _⟩ := hmem p.1 false
          (hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
        refine ⟨vt, hvt, hfun p.1 p.2 vt (functionDecls_mem hp) (by rw [Ctx.extend_lookup, hvt]; rfl), ?_,
          covers_functionDecls hcov hp⟩
        have := List.all_eq_true.mp hdw _ (lookup_mem hvt)
        simpa [Ctx.wf, Ctx.extend] using this
      have hfnty : ∀ j (hj : j < (functionDecls body).length) vt,
          decls.lookup (functionDecls body)[j].1 = some vt →
          ValueHasType (fnTy (W₂.dropEnv s.envs.size) sa' (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) (.object (sa'.objs.size + 2 * j)) (vt.ty.subst (σ ++ σc)) := by
        intro j hj vt hvt
        obtain ⟨vt', hvt', hf, _⟩ := hfd' _ (List.getElem_mem hj)
        rw [hvt] at hvt'
        cases hvt'
        obtain ⟨a, r, ps, rest, res, hF⟩ : ∃ a r ps rest res, vt.ty = .fn a r ps rest res := by
          generalize hT : vt.ty = T at hf
          generalize hg' : (functionDecls body)[j].2 = g at hf
          cases hf; exact ⟨_, _, _, _, _, rfl⟩
        refine ValueHasType.of_fn (withFns_objs_fn _ sa'.objs.size (functionDecls body) j hj) ?_
          ⟨_, _, _, _, _, by rw [hF, Ty.subst_fn]⟩
        simp only [ObjTy.view, declTy, hvt, Option.map_some, Option.getD_some]
        exact sub_refl _
      have hRd₂ : ∀ x vt, decls.lookup x = some vt → ∃ b, ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }.vars ++ Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x = some b ∧
          (vt.mutable = true → b.mutable = true) ∧ ∀ v, b.value = some v → ValueHasType (fnTy (W₂.dropEnv s.envs.size) sa' (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) v (vt.ty.subst (σ ++ σc)) := by
        intro x vt hx
        have hxd : x ∈ decls.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hx)
        have hxn : x ∉ names := fun h => hdisj x h hxd
        rw [hRA₂ x hxn (fresh_lookup_none hfd hxd).2]
        rcases hdcls x vt hx with hl' | hf'
        · obtain ⟨⟨x', m⟩, hxm, rfl⟩ := List.mem_map.mp hl'
          obtain ⟨vt', hvt', hm⟩ := hlex x' m hxm
          rw [hx] at hvt'; cases hvt'
          rw [lookup_declared_mem (by simpa using (List.nodup_append.mp hnd).1) hxm, Option.some_or]
          exact ⟨_, rfl, fun h => by rw [← hm]; exact h, fun v hv => by cases hv⟩
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
          rw [lookup_declared_none (hfdl _ hp), Option.none_or,
            Logic.functionBindings_lookup _ _ (List.nodup_append.mp hnd).2.1 j hj]
          exact ⟨_, rfl, fun _ => rfl, fun v hv => by cases hv; exact hfnty j hj vt hx⟩
      have hRn₂ : ∀ x, x ∉ names → decls.lookup x = none → x ≠ "arguments" → ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }.vars ++ Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x = none := by
        intro x hxn hxd hxa
        have hxk : x ∉ decls.map (·.1) := fun h => by
          have := lookup_isSome_of_mem h; rw [hxd] at this; cases this
        rw [hRA₂ x hxn hxa, lookup_declared_none (fun h => hxk (hindecl x (List.mem_append_left _ h))),
          Option.none_or]
        exact Logic.lookup_none_of_not_mem (by
          rw [Logic.functionBindings_keys]; exact fun h => hxk (hindecl x (List.mem_append_right _ h)))
      have hrecp₂ : ∀ x vt, pdecls.lookup x = some vt → ∃ b, ({ r₂ with vars := r₂.vars ++ declared (lexicalNames body) }.vars ++ Logic.functionBindings sa'.objs.size (functionDecls body)).lookup x = some b ∧
          ∀ v, b.value = some v → ValueHasType (fnTy (W₂.dropEnv s.envs.size) sa' (entryTy (σ ++ σc) (decls ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned (decls ++ pdecls)) (σ ++ σc) decls (functionDecls body)) v (vt.ty.subst (σ ++ σc)) := by
        intro x vt hx
        have hW₁n : (fnTy W sa (entryTy (σ ++ σc) ([] ++ pdecls)) (entryShared (Function.mk nm params restPat body fk).summary.innerAssigned ([] ++ pdecls)) (σ ++ σc) [] []).envs sa.envs.size = some (entryTy (σ ++ σc) ([] ++ pdecls)) := by
          rw [(withFns_envs _ _ _).1]; simp [StoreTy.withEnv]
        have hW₂n := (hst₂.ext.2 _ _ hW₁n).1
        obtain ⟨-, e, he, hbt⟩ := hst₂.ok.envs _ _ hW₂n
        rw [hr₂] at he; cases he
        obtain ⟨b, hb, hbv⟩ := hbt x _ (lookup_entryTy_mem (by simpa using hx))
        exact ⟨b, by simp only [List.lookup_append, hb, Option.some_or],
          fun v hv => ValueHasType.mono_objs hobjF _ (hbv v hv)⟩
      obtain ⟨_, hΨr, htysr, hbdsr⟩ := BindsRest.flowFrom (by simpa using hE) (hpn ▸ hbp) hbr
      cases hΨr
      have hthis₂ : ∃ v, ThisIs (fnState sa' { r₂ with vars := r₂.vars ++ declared (lexicalNames body) } (functionDecls body)) sa'.envs.size v ∧
          ValueHasType (W₂.dropEnv s.envs.size) v ((Γc.enter pdecls tps₀ (if fk = .arrow then Γc.this else recv₀) res₀ (Function.mk nm params restPat body fk).summary.innerAssigned).this.subst (σ ++ σc)) := by
        obtain ⟨v, hv, hty⟩ := hf₂.this
        refine ⟨v, ?_, ValueHasType.mono_objs (W := W₂) (W' := W₂.dropEnv s.envs.size) (fun _ _ h => h) _ hty⟩
        have h := ThisIs.reenter (fds := functionDecls body) (r' := { r₂ with vars := r₂.vars ++ declared (lexicalNames body) }) hsize hc₂ hr₂'
          (by rw [← hsz]; exact hv) rfl rfl
        rw [hsa'] at h
        rw [hidx]
        exact h
      obtain ⟨ht₃, hstep₃⟩ := entry_typed (W := (W₂.dropEnv s.envs.size)) (sa := sa') (decls := decls) (fds := functionDecls body)
        (R := { r₂ with vars := r₂.vars ++ declared (lexicalNames body) }) (Ψ := (Ψr.declare ((lexicalNames body).map (·.1))).capture
          (Stmt.summaries (body.filter (· matches .funDecl ..))).inner) (Ψp := Ψr)
        hsa₂ hl₂ hfc₂ hclo₂' hsh₂ hwfc hσ htps hpn hpm (hpn ▸ hfp) hfd (hwfe.extend hdw (fresh_arguments hfd))
        (by simp [Ctx.extend, Ctx.enter, hσ, hσc]) (hcls.append hclc) (by simp [hro₂, paramEntry])
        (by simp [hru₂, paramEntry])
        (show r₂.indirect = [] from (hst₂.preserves.indirect _ _ _ hn₁ hr₂).trans rfl) hEwf₂ hdsnd hRp₂ hRd₂ hRn₂ hrecp₂
        (fun q hq => by simpa [entryFlow, hnm] using htysr q hq)
        (List.eq_nil_iff_forall_not_mem.mpr fun q hq => by simpa [entryFlow] using hbdsr q hq) rfl rfl hthis₂
        hfd' (fun p hp => hnorm p hp)
      have hpre := Step.trans hs henv₀ hpop hstep₃
      have hn₃ := fnState_env?_new (s := sa') (r := { r₂ with vars := r₂.vars ++ declared (lexicalNames body) }) (fds := functionDecls body)
      have hdin : DeclaredIn (fnState sa' { r₂ with vars := r₂.vars ++ declared (lexicalNames body) } (functionDecls body)) sa'.envs.size (lexNames body) := by
        refine ⟨_, hn₃, fun x hx => ?_⟩
        have hxd : x ∈ decls.map (·.1) := hindecl x (List.mem_append_left _ hx)
        obtain ⟨vt, hvt⟩ := Option.isSome_iff_exists.mp (lookup_isSome_of_mem hxd)
        obtain ⟨b, hb, _⟩ := hRd₂ x vt hvt
        dsimp only
        rw [hb]
        rfl
      have ho := (safe_stmts (k := k - 1) (fun j _ => ihe j (by omega)) (fun j _ => ihs j (by omega))
        (n := i + 1) (by omega) hbody hbs hcov hdin ht₃).mono (fun _ h => h) (fun h => h) (fun _ h => h)
        (fun _ _ _ _ h => h.1)
      have ho' := Out.within hs henv₀ hpre (by rw [hidx]; exact Nat.le_refl _) hn₃ (by simp [hro₂, paramEntry])
        (Step.refl ht₃.store _ {} (lexNames body)) ho
      exact callOut_bodyResult (hshb _ (fun y hy => by simp at hy ⊢; exact or_assoc.mpr hy)) (fun h => hend (by simpa using h))
        (ho'.mono (fun _ h => h) (fun h => h) (fun _ h => h) (fun _ _ _ _ h => h.2.2))
    · -- with parameter expressions, the body is a block in a record of its own
      simp only [bodyRun, ↓reduceIte]
      have hblk := safe_evalBlock (k := i + 2) (fun j hj => ihe j (by omega)) (fun j hj => ihs j (by omega))
        hbody hsc hcovb ht₂
      have ho := Out.within hs henv₀ hstep₀ hle₀ hn₁ rfl hst₂
        (hblk.mono (fun _ h => h) (fun h => h) (fun _ h => by cases h) (fun _ _ _ _ h => h))
      exact callOut_bodyResult (hshb _ (fun y hy => by simp at hy ⊢; exact or_assoc.mpr hy)) hend
        (ho.mono (fun _ h => h) (fun h => h) (fun _ h => h) (fun _ _ _ _ h => h.2.2))
  | _ => rw [hk] at hok; exact hok.elim

end JS.Types
