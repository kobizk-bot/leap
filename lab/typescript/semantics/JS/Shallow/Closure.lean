import JS.Shallow.Callback
import JS.Shallow.Construct

/-!
# Function values: arrow functions, callback parameters and the array methods

An arrow function `(x, i) => e` passed as an argument is a closure of the current environment
(`evalExpr_arrow`). Its call runs the body in a function environment record without `arguments`
or `this` (`callFunction_arrowFunction`), which `Fn.arrow` represents; `link_arrow` and
`Callback.of_arrow` turn a simulation of the body, whose scope holds the parameters, into a
`Callback` for its model, a total Lean function of the parameters. The variables the arrow
captures are read from the closure's environment as constants of the model: scalars
(`pure_outer`), arrays (`simArr_outer`) and callbacks (`cbName_outer`), from facts about the
environment in the state of the call that every later world keeps.

The judgments of expressions with function values: `SimCb` (an expression whose value is a
closure implementing a callback model: an arrow, `simCb_arrow`, or a name bound to one,
`CbName.simCb`), `SimElemCb` and `SimRedCb` (the same as `Array.prototype` methods call it),
`SimArr` (an array receiver without effects) and `SimArgs` (the arguments of a callback call).
A function-typed parameter is a variable of value `SVal.fn`, pinned to a closure that implements
its model from the call's state (`cbName_var`); `simE_callback` calls it, `argsK_cb` passes a
callback to a module function, and `simObj_filter`, `simObj_map`, `simE_arrSome`, `simE_arrEvery`,
`simE_arrFind`, `simE_arrFindIndex`, `simE_arrReduce`, `simE_arrIncludes` and `simE_arrIndexOf` call the
methods of arrays. `cond_eff` is a condition that may call callbacks; `sim_throw` is a `throw`,
which the models leave the fragment at. A function may return a pair of arrays as a new two-element array
of their objects (`sim_return_pair`).
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Calls of arrow functions -/

/-- The body of an arrow function with identifier parameters, no `var` or function declarations,
and no name `arguments`. -/
structure ArrowFunction (c : Closure) (names : List String) (body : List Stmt) : Prop where
  kind : c.kind = .arrow
  code : ∃ name, c.code = .function (.mk name (names.map .ident) none body .arrow)
  vars : varNames body = []
  funs : functionDecls body = []
  nodup : (names ++ (lexicalNames body).map Prod.fst).Nodup
  arguments : "arguments" ∉ names ++ (lexicalNames body).map Prod.fst

/-- The function environment record of a call of an arrow function after its instantiation: the
parameters bound to the arguments and the body's lexical declarations, without `arguments` or
`this`. -/
def arrowEnvRec (c : Closure) (names : List String) (args : List Value) (lex : List (String × Bool)) : EnvRec :=
  { vars := paramBindings names args ++ lex.map fun p => (p.1, ⟨none, p.2⟩), outer := some c.env }

theorem evalBody_arrow {s : State} {c : Closure} {names : List String} {body : List Stmt}
    {args : List Value} {Q : Post Value} (hc : ArrowFunction c names body)
    (h : Total (evalStmts · s.envs.size body) (StmtPost.ofCall Q).post
      { s with envs := s.envs.push (arrowEnvRec c names args (lexicalNames body)) }) :
    Total (evalBody · c s.envs.size args) Q { s with envs := s.envs.push { outer := some c.env, thisBinding := none } } := by
  obtain ⟨hkind, ⟨name, hcode⟩, hvar, hfun, hnodup, harg⟩ := hc
  have hnd := List.nodup_append.1 hnodup
  let R1 : EnvRec := { outer := some c.env, thisBinding := none }
  let R2 : EnvRec := { R1 with vars := names.map fun x => (x, ⟨none, true⟩) }
  let R3 : EnvRec := { R2 with vars := [] ++ paramBindings names args ++ [] }
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalBody, hcode, hkind]
  apply Total.of_succ
  conv => enter [1, k]; simp only [instantiateFunction, hcode, hkind, flatMap_boundNames_idents,
    any_containsExpression_idents, hvar, hfun, List.map_nil, List.append_nil, Bool.false_or, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.forIn_nil, pure_bind, bind_assoc, instantiateLexical]
  refine Total.bind_step (fun _ => run_forIn_declare s true names R1 hnd.1 (fun x hx => rfl)) ?_
  refine Total.bind_converges (converges_bindParams s names args [] [] R2 (by simp [R2])
    hnd.1 (fun x hx => ⟨by simp, by simp⟩)) ?_
  refine Total.bind_step (fun _ => run_forIn_declare_lexical s (lexicalNames body) R3 hnd.2.1
    (fun p hp => ?_)) ?_
  · apply lookup_none_of_not_mem
    simp only [R3, List.append_nil, List.nil_append, paramBindings_keys]
    exact fun hm => hnd.2.2 _ hm _ (List.mem_map_of_mem hp) rfl
  · refine Total.state_eq (s := { s with
        envs := s.envs.push (arrowEnvRec c names args (lexicalNames body)) }) ?_
      (by simp [arrowEnvRec, R3, R2, R1])
    apply Total.bind
    refine Total.mono h.succ (fun cpl s1 hc => ?_) (fun _ _ h => h)
    cases cpl <;> exact Total.pure hc

/-- A call of an arrow function: its body runs in a new function environment record with the
parameters bound to the arguments. -/
theorem callFunction_arrowFunction {s : State} {l : Loc} {thisV : Value} {args : List Value} {Q : Post Value}
    {o : Obj} {c : Closure} {names : List String} {body : List Stmt}
    (ho : s.obj? l = some o) (hk : o.kind = .closure c) (hc : ArrowFunction c names body)
    (h : Total (evalStmts · s.envs.size body) (StmtPost.ofCall Q).post
      { s with envs := s.envs.push (arrowEnvRec c names args (lexicalNames body)) }) :
    Total (callFunction · (.object l) thisV args) Q s := by
  apply Total.of_succ
  conv => enter [1, k]; simp only [callFunction, newFunctionEnv, hc.kind]
  refine Total.bind_run (fun _ => run_getObj ho) ?_
  simp only [hk, hc.kind, Bool.false_eq_true, ↓reduceIte]
  refine Total.bind_step (fun _ => run_allocEnv _) ?_
  exact evalBody_arrow hc h

section link

variable {σ ν ρ : Type} [VarNames ν] [Vars σ ν] [Ret ρ]

/-- The fixed parts of a call of the arrow function `cl` from `s`, which is its own realm: the
body keeps every cell of the caller's state and writes no object of it. -/
def arrowCtx (s : State) (cl : Closure) : Fn ν :=
  ⟨s, s, s.envs.size, cl.env, ⟨none, none, .undefined⟩, 0, [], [], [], [], true, none, [], [], []⟩

theorem paramBindings_valid {s : State} {params : Scope ν} {L : ν → Loc} {s₀ : σ} {args : List Value}
    (hscalar : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = false)
    (hargs : paramBindings (params.map fun sl => VarNames.name sl.var) args = params.map (bindingOf L s₀)) :
    ∀ xb ∈ paramBindings (params.map fun sl => VarNames.name sl.var) args, ∀ v, xb.2.value = some v → v.Valid s := by
  rw [hargs]
  intro xb hxb v hv
  obtain ⟨sl, hsl, rfl⟩ := List.mem_map.1 hxb
  have := hscalar sl hsl
  simp only [bindingOf] at hv
  split at hv
  · cases hv; cases h : Vars.val s₀ sl.var <;> simp_all [SVal.isObj, SVal.enc, Value.Valid]
  · cases hv

/-- A call of an arrow function whose body simulates the shallow statement `m` from the shallow
state `s₀` of its scalar arguments. -/
theorem link_arrow {s : State} {l : Loc} {o : Obj} {cl : Closure} {body : List Stmt} {thisV : Value}
    {args : List Value} (hw : World s) (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : ArrowFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (L : ν → Loc) (s₀ : σ)
    (hscalar : ∀ sl ∈ params, (Vars.val s₀ sl.var).isObj = false)
    (hoks : ∀ sl ∈ params, (Vars.val s₀ sl.var).Ok)
    (hargs : paramBindings (params.map fun sl => VarNames.name sl.var) args = params.map (bindingOf L s₀))
    (hhost : HostRep s (Vars.rand s₀) s)
    {m : SM σ ρ Unit} {scN : Scope ν}
    (hbody : Sims (arrowCtx s cl) [params ++ lex] body m [scN] (FnA params))
    (hns : m s₀ ≠ .stuck) {Q : Post Value} (hq : FnExit (arrowCtx s cl) params scN (m s₀) Q) :
    Total (callFunction · (.object l) thisV args) Q s := by
  refine callFunction_arrowFunction ho hk hc ?_
  let Δ : Fn ν := arrowCtx s cl
  let R := arrowEnvRec cl (params.map fun sl => VarNames.name sl.var) args (lexicalNames body)
  have hrec : R = Δ.record ((params ++ lex).map (bindingOf L s₀)) := by
    simp only [R, Δ, arrowEnvRec, arrowCtx, Fn.record, Fn.pre, ↓reduceIte, List.nil_append, List.map_append, hargs,
      hlex, List.map_map]
    congr 2
    exact List.map_congr_left fun sl hsl => by simp [bindingOf, hlinit sl hsl]
  have hwf : EnvWF s s.envs.size R := by
    refine ⟨fun e he => ?_, fun xb hxb v hv => ?_, fun b hb => by cases hb⟩
    · cases he; exact hw.closure_env ho hk
    · simp only [R, arrowEnvRec, List.mem_append] at hxb
      rcases hxb with hxb | hxb
      · exact paramBindings_valid hscalar hargs xb hxb v hv
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hxb; cases hv
  have hw' := hw.pushEnv hwf
  have hlive : ∀ x, Live [params ++ lex] x → ∃ sl ∈ params, sl.var = x := by
    rintro x ⟨sl, hsl, rfl, hi⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hsl
    rcases hsl with hsl | hsl
    · exact ⟨sl, hsl, rfl⟩
    · rw [hlinit sl hsl] at hi; cases hi
  have hr : RepL Δ L [Δ.fenv] [params ++ lex] s₀ { s with envs := s.envs.push R } := by
    refine ⟨hw, hw', Extends.pushEnv R, KeepsBut.of_extends (Extends.pushEnv R), Extends.refl s, Nat.le_refl _,
      hw.closure_env ho hk, .fn (by rw [← hrec]; exact env?_top), hnd, ?_, ?_, ?_, (fun p hp => by cases hp),
      (fun p hp => by cases hp), ?_, fun r hr => by simp [Δ, arrowCtx] at hr, ?_,
      fun p hp => by simp [Δ, arrowCtx] at hp,
      FrozenOk.of_none rfl fun x hx => by
        rcases hx with hx | hx
        · obtain ⟨sl, hsl, rfl⟩ := hlive x hx
          exact SVal.frozen_of_not_obj (hscalar sl hsl)
        · simp [Δ, arrowCtx] at hx,
      hhost.congr rfl⟩
    · intro x hx
      obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      exact hoks sl hsl
    · intro x hx hob
      obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      rw [hscalar sl hsl] at hob; cases hob
    · intro x y hx _ _ _ _ hwr
      simp [Δ, arrowCtx] at hwr
    · intro x hx
      obtain ⟨sl, hsl, rfl⟩ := hlive x hx
      rw [SVal.inner_of_not_obj (hscalar sl hsl)]
      exact ⟨fun m hm => (by cases hm), fun _ => by simp⟩
    · rintro x (hx | hx) m hm
      · obtain ⟨sl, hsl, rfl⟩ := hlive x hx
        have := hscalar sl hsl
        cases hv : Vars.val s₀ sl.var <;> simp_all [SVal.isObj, SVal.fieldLocs]
      · simp [Δ, arrowCtx] at hx
  refine Total.mono (hbody Δ.fenv [] s₀ _ ⟨L, hr⟩ hns) (fun cpl st' hcpl => ?_) (fun v st' hv => ?_)
  · revert hq hcpl
    cases m s₀ with
    | ok u s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', hL'⟩ := hcpl
      exact hq L' st' hL'
    | ret r s' =>
      intro hq hcpl
      cases cpl <;> simp only [outPost, StmtPost.post] at hcpl
      obtain ⟨L', x, ⟨sc, rfl, hpre⟩, hL', hrel⟩ := hcpl
      exact hq.1 L' sc st' _ hpre hL' hrel
    | brk => intro hq; exact hq.elim
    | cont => intro hq; exact hq.elim
    | stuck => intro hq; exact hq.elim
  · revert hq hv
    cases m s₀ <;> intro hq hv <;> simp only [outPost, StmtPost.post, StmtPost.ofCall] at hv ⊢ <;>
      first | exact hv.elim | exact hq.elim | skip
    obtain ⟨ht, L', x, ⟨sc, rfl, hpre⟩, hL'⟩ := hv
    exact hq.2 ht L' sc st' v hpre hL'

/-- An arrow function's body simulates its model: the closure at `l` of the state `st₀` implements
the model `mdl`, whose arguments are the initial shallow states `init a` of the body. -/
theorem Callback.of_arrow {α β : Type} [Args α] [Prim β] [Ret β] {st₀ : State} {l : Loc} {cl : Closure}
    {o : Obj} {body : List Stmt} (ho : st₀.obj? l = some o) (hk : o.kind = .closure cl) (params lex : Scope ν)
    (hc : ArrowFunction cl (params.map fun sl => VarNames.name sl.var) body)
    (hlex : lexicalNames body = lex.map fun sl => (VarNames.name sl.var, sl.mutable))
    (hlinit : ∀ sl ∈ lex, sl.init = false)
    (hnd : ("arguments" :: "this" :: names [params ++ lex]).Nodup)
    (init : α → σ) (mdl : α → β) (hnr : ∀ s : σ, Vars.rand s = none)
    (hscalar : ∀ a, ∀ sl ∈ params, (Vars.val (init a) sl.var).isObj = false)
    (hoks : ∀ a, ∀ sl ∈ params, (Vars.val (init a) sl.var).Ok)
    (hargs : ∀ s a vs, Args.rel s a vs → ∀ L : ν → Loc,
      paramBindings (params.map fun sl => VarNames.name sl.var) vs = params.map (bindingOf L (init a)))
    {m : SM σ β Unit} {scN : Scope ν}
    (hbody : ∀ s, World s → KeepsBut st₀ s [] → Sims (arrowCtx s cl) [params ++ lex] body m [scN] (FnA params))
    (hm : ∀ a, ∃ s', m (init a) = .ret (mdl a) s')
    (hret : ∀ s₀ ps (r : β) w st, Ret.rel s₀ ps r w st → w = Enc.enc r) (hthrown : ∀ r : β, ¬Ret.thrown r) :
    Callback st₀ [] l mdl := by
  refine ⟨⟨o, cl, ho, hk⟩, by simp, fun s hw hks a vs thisV hrel _ _ => ?_⟩
  have ho' : s.obj? l = some o := (hks.obj l (lt_of_obj? ho) (by simp)).trans ho
  obtain ⟨s', hms⟩ := hm a
  refine link_arrow hw ho' hk params lex hc hlex hlinit hnd (fun _ => 0) (init a) (hscalar a) (hoks a)
    (hargs s a vs hrel _) (by unfold HostRep; rw [hnr]; rfl) (hbody s hw hks) (by rw [hms]; simp) ?_
  rw [hms]
  exact ⟨fun L sc st' w _ hr hrel' => ⟨hret _ _ _ _ _ hrel', hr.world, KeepsBut.extends_nil hr.keeps,
    by have h := hr.host; unfold HostRep at h; rw [hnr] at h; exact h⟩,
    fun ht => (hthrown _ ht).elim⟩

end link

/-! ## Creating arrow functions -/

/-- The function object an arrow function expression creates. -/
def arrowFunctionObj (f : Function) (env : EnvLoc) (fp : Loc) : Obj :=
  { kind := .closure { code := .function f, env, kind := .arrow, homeObject := none },
    props := [(.string lengthKey, .data (.number (.ofNat (expectedArgumentCount (match f with
        | .mk _ ps _ _ _ => ps)))) false false),
      (.string (JSString.ofString "name"), .data (.string (JSString.ofString "")) false false)],
    proto := some fp }

theorem run_makeFunctionExpression_arrow {s : State} {ps : List Pattern} {r : Option Pattern} {b : List Stmt}
    {env : EnvLoc} :
    run (makeFunctionExpression (.mk none ps r b .arrow) env (JSString.ofString "")) s =
      (.ok (.object s.objs.size),
        { s with objs := s.objs.push (arrowFunctionObj (.mk none ps r b .arrow) env s.intrinsics.functionPrototype) }) := by
  simp [makeFunctionExpression, makeClosure, run_bind, functionPrototypeOf, intrinsics, run_get,
    ordinaryFunctionCreate, arrowFunctionObj, Function.nameOr]
  rfl

/-- An arrow function expression evaluates to a new closure of the current environment. -/
theorem evalExpr_arrow {s : State} {E : EnvLoc} {ps : List Pattern} {r : Option Pattern} {b : List Stmt}
    {Q : Post Value}
    (h : Q.ok (.object s.objs.size)
      { s with objs := s.objs.push (arrowFunctionObj (.mk none ps r b .arrow) E s.intrinsics.functionPrototype) }) :
    Total (evalExpr · E (.function (.mk none ps r b .arrow))) Q s := by
  apply Total.of_succ
  exact Total.of_forall (o := (.ok _, _)) (fun _ => by simp only [evalExpr]; exact run_makeFunctionExpression_arrow) h

theorem World.pushArrow {s : State} {E : EnvLoc} {f : Function} (hw : World s) (hE : E < s.envs.size) :
    World { s with objs := s.objs.push (arrowFunctionObj f E s.intrinsics.functionPrototype) } := by
  refine hw.pushObj ⟨fun q hq => ?_, fun kp hkp => ?_, ?_⟩
  · simp [arrowFunctionObj] at hq; subst hq; exact hw.realm.functionPrototype
  · simp only [arrowFunctionObj, List.mem_cons, List.not_mem_nil, or_false] at hkp
    rcases hkp with rfl | rfl <;> trivial
  · simp only [arrowFunctionObj, KindWF, ClosureWF]
    exact ⟨hE, by simp⟩


theorem lookupVar_extends {s s' : State} (hx : Extends s s') {e : EnvLoc} (he : e < s.envs.size) (x : String) :
    lookupVar s' e x = lookupVar s e x := by
  unfold lookupVar; rw [lookupBinding_envs_eq hx.env he]

section dispatch

set_option maxRecDepth 100000

theorem findBuiltin_array_filter : findBuiltin ("Array.prototype." ++ "filter") =
    some { name := "Array.prototype.filter", call := fun _ => Builtins.Array.iterate "filter" } := rfl
theorem findBuiltin_array_map : findBuiltin ("Array.prototype." ++ "map") =
    some { name := "Array.prototype.map", call := fun _ => Builtins.Array.iterate "map" } := rfl
theorem findBuiltin_array_some : findBuiltin ("Array.prototype." ++ "some") =
    some { name := "Array.prototype.some", call := fun _ => Builtins.Array.iterate "some" } := rfl
theorem findBuiltin_array_every : findBuiltin ("Array.prototype." ++ "every") =
    some { name := "Array.prototype.every", call := fun _ => Builtins.Array.iterate "every" } := rfl
theorem findBuiltin_array_find : findBuiltin ("Array.prototype." ++ "find") =
    some { name := "Array.prototype.find", call := fun _ => Builtins.Array.iterate "find" } := rfl
theorem findBuiltin_array_findIndex : findBuiltin ("Array.prototype." ++ "findIndex") =
    some { name := "Array.prototype.findIndex", call := fun _ => Builtins.Array.iterate "findIndex" } := rfl
theorem findBuiltin_array_forEach : findBuiltin ("Array.prototype." ++ "forEach") =
    some { name := "Array.prototype.forEach", call := fun _ => Builtins.Array.iterate "forEach" } := rfl
theorem findBuiltin_array_reduce : findBuiltin ("Array.prototype." ++ "reduce") =
    some { name := "Array.prototype.reduce", call := fun _ => Builtins.Array.reduce false } := rfl
theorem findBuiltin_array_arrIncludes : findBuiltin ("Array.prototype." ++ "includes") =
    some { name := "Array.prototype.includes", call := fun _ => Builtins.Array.search "includes" } := rfl
theorem findBuiltin_array_arrIndexOf : findBuiltin ("Array.prototype." ++ "indexOf") =
    some { name := "Array.prototype.indexOf", call := fun _ => Builtins.Array.search "indexOf" } := rfl

/-- A call of a method of `Array.prototype` that the realm certifies, on a dense array. -/
theorem evalExpr_call_arrayMethod {st : State} {E : EnvLoc} {obj : Expr} {name : String} {args : List ArrayElem}
    {l : Loc} {vals : List Value} {b : Builtin} {Q : Post Value} (hn : name ∈ arrayMethodNames) (hw : World st)
    (hobj : evalPure st E obj = some (.object l)) (hd : DenseArray st l vals)
    (hb : findBuiltin ("Array.prototype." ++ name) = some b)
    (h : Total (evalArgs · E args) ⟨fun vs st1 => ExtendsH st st1 ∧
      Total (fun k => b.call k (callFunction k) (.object l) vs) Q st1, Q.throw⟩ st) :
    Total (evalExpr · E (.call (.member obj name) args)) Q st := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hd.getPropP_method (key := .string (ofString name))
    (name := "Array.prototype." ++ name) hw (by
      simp only [arrayMethodNames, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by
      simp only [arrayMethodNames, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun o ho => by
      obtain ⟨am, ham, hm⟩ := hw.realm.arrayMethods
      rw [ham] at ho; cases ho; exact hm name hn)
  refine evalExpr_call_member hobj hf (Total.mono h (fun vs st1 ⟨hx, ht⟩ => ?_) (fun _ _ h => h))
  have hfo' : st1.obj? f = some fo := (hx.obj f (lt_of_obj? hfo)).trans hfo
  exact ⟨⟨f, fo, rfl, hfo', Or.inr ⟨_, hk⟩⟩, callFunction_builtin hfo' hk hb ht⟩

end dispatch

section judgments

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A callback expression: it evaluates, in a later world that keeps every cell, to a closure that
implements the callback model of the state. -/
def SimCb {α β : Type} [Args α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → α → β) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ ExtendsH st st' ∧ ∃ l, v = .object l ∧ Callback st' [] l (f s),
      fun _ _ => False⟩ st

/-- A name bound to a callback: its value is a closure that implements the callback model. -/
def CbName {α β : Type} [Args α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (x : String) (f : σ → α → β) : Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st → ∃ l, lookupVar st E x = some (.object l) ∧ Callback st [] l (f s)

theorem CbName.simCb {α β : Type} [Args α] [Prim β] {x : String} {f : σ → α → β} (h : CbName Δ scs x f) :
    SimCb Δ scs (.ident x) f := by
  intro L E es s st hr
  obtain ⟨l, hl, hcb⟩ := h L E es s st hr
  exact Total.of_converges (evalP_converges (.ident x) (v := .object l) hl) ⟨hr.world, ExtendsH.refl st, l, rfl, hcb⟩

/-- A function-typed variable, pinned to the location of a closure that implements `m` from the
call's state. -/
theorem cbName_var {α β : Type} [Args α] [Prim β] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (hfn : ∀ s : σ, Vars.val s sl.var = .fn) {l : Loc} (hpin : (sl.var, l) ∈ Δ.pins) {m : α → β}
    (hcb : Callback Δ.s₀ Δ.owned l m) : CbName Δ scs (VarNames.name sl.var) (fun (_ : σ) => m) := by
  intro L E es s st hr
  refine ⟨l, ?_, (hcb.later hr.keeps).nil⟩
  rw [hr.read_obj hsl hinit (hfn s) rfl, hr.pins _ hpin]

/-- A name the scopes do not bind, read from the closure's environment: a callback of the
closure's environment in the call's state. -/
theorem cbName_outer {α β : Type} [Args α] [Prim β] {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments")
    {l : Loc} (hl : lookupVar Δ.s₀ Δ.menv x = some (.object l)) {m : α → β} (hcb : Callback Δ.s₀ Δ.owned l m) :
    CbName Δ scs x (fun (_ : σ) => m) := by
  intro L E es s st hr
  refine ⟨l, ?_, (hcb.later hr.keeps).nil⟩
  unfold lookupVar at hl ⊢
  rw [hr.chain.lookupBinding_outer hr.menv_lt_fenv hx ha, lookupBinding_envs_eq hr.keeps.env hr.menv]
  exact hl

/-- A scalar the scopes do not bind, read from the closure's environment. -/
theorem pure_outer {α : Type} [Enc α] {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") {c : α}
    (hl : lookupVar Δ.s₀ Δ.menv x = some (Enc.enc c)) (hok : Enc.ok c) :
    SimPure Δ scs (.ident x) (fun (_ : σ) => some c) := by
  intro L E es s st a hr ha'
  cases ha'
  refine ⟨?_, hok⟩
  simp only [evalP]
  unfold lookupVar at hl ⊢
  rw [hr.chain.lookupBinding_outer hr.menv_lt_fenv hx ha, lookupBinding_envs_eq hr.keeps.env hr.menv]
  exact hl

/-- An array without effects: it evaluates to an array holding the shallow array. -/
def SimArr {α : Type} [Prim α] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → Option (Array α)) : Prop :=
  pureSyntax e = true ∧ ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    ∃ l, evalP st E e = some (.object l) ∧ DenseArray st l (a.toList.map Enc.enc)

theorem simArr_var {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = Shape.toS (get s)) :
    SimArr Δ scs (.ident (VarNames.name sl.var)) (fun s => some (get s)) := by
  refine ⟨rfl, fun L E es s st a hr ha => ?_⟩
  cases ha
  exact ⟨L sl.var, by simpa [evalP] using hr.read_obj hsl hinit (hget s) (Shape.obj _),
    hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) (Shape.obj _)⟩

/-- An array the scopes do not bind, read from the closure's environment, which the call keeps. -/
theorem simArr_outer {α : Type} [Prim α] {x : String} (hx : x ∉ names scs) (ha : x ≠ "arguments") {l : Loc}
    (hl : lookupVar Δ.s₀ Δ.menv x = some (.object l)) (hown : l ∉ Δ.owned) {c : Array α}
    (hd : DenseArray Δ.s₀ l (c.toList.map Enc.enc)) :
    SimArr Δ scs (.ident x) (fun (_ : σ) => some c) := by
  refine ⟨rfl, fun L E es s st a hr ha' => ?_⟩
  cases ha'
  refine ⟨l, ?_, ?_⟩
  · simp only [evalP]
    unfold lookupVar at hl ⊢
    rw [hr.chain.lookupBinding_outer hr.menv_lt_fenv hx ha, lookupBinding_envs_eq hr.keeps.env hr.menv]
    exact hl
  · unfold DenseArray at hd ⊢
    rw [hr.keeps.obj l (lt_of_obj? hd) hown, hd, hr.keeps.intrinsics]

/-- The arguments of a callback call, without effects: their values encode the shallow tuple. -/
def SimArgs {α : Type} [Args α] (Δ : Fn ν) (scs : List (Scope ν)) (args : List ArrayElem) (f : σ → Option α) :
    Prop :=
  ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
    ∃ vs, evalPureArgs st E args = some vs ∧ Args.rel st a vs ∧ ∀ v ∈ vs, v.Valid st

theorem simArgs_one {α : Type} [Prim α] {e : Expr} {f : σ → Option α} (h : SimPure Δ scs e f)
    (hp : pureSyntax e = true) : SimArgs Δ scs [.expr e] f := by
  intro L E es s st a hr ha
  obtain ⟨he, -⟩ := h L E es s st a hr ha
  exact ⟨[Enc.enc a], by simp [evalPureArgs, evalPure_eq_evalP e hp, he], ⟨_, _, rfl, rfl⟩,
    by simpa using Prim.valid a st⟩

theorem simArgs_cons {α β : Type} [Prim α] [Args β] {e : Expr} {rest : List ArrayElem} {f : σ → Option α}
    {g : σ → Option β} (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hr : SimArgs Δ scs rest g) :
    SimArgs Δ scs (.expr e :: rest) (fun s => (f s).bind fun a => (g s).map (a, ·)) := by
  intro L E es s st p hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
  obtain ⟨a, ha, b, hb, rfl⟩ := hm
  obtain ⟨he, -⟩ := h L E es s st a hrep ha
  obtain ⟨vs, hvs, hrel, hval⟩ := hr L E es s st b hrep hb
  refine ⟨Enc.enc a :: vs, by simp [evalPureArgs, evalPure_eq_evalP e hp, he, hvs], ⟨_, _, rfl, rfl, hrel⟩, ?_⟩
  intro v hv
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact Prim.valid a st
  · exact hval v hv

theorem simArgs_arr {α : Type} [Prim α] {e : Expr} {f : σ → Option (Array α)} (h : SimArr Δ scs e f) :
    SimArgs Δ scs [.expr e] f := by
  intro L E es s st a hr ha
  obtain ⟨l, he, hd⟩ := h.2 L E es s st a hr ha
  exact ⟨[.object l], by simp [evalPureArgs, evalPure_eq_evalP e h.1, he], ⟨_, _, rfl, l, rfl, hd⟩,
    fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact hd.lt⟩

/-- A call of a callback bound to a name, with arguments without effects. -/
theorem simE_callback {α β : Type} [Args α] [Prim β] {g : String} {args : List ArrayElem}
    {fa : σ → Option α} {m : σ → α → β} (hg : CbName Δ scs g m) (ha : SimArgs Δ scs args fa) :
    SimE Δ scs (.call (.ident g) args) (fun s => ((fa s).map fun a => m s a).map fun b => (b, s)) := by
  intro L E es s st b s' hr hm
  simp only [Option.map_map, Function.comp_def, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a, ha', rfl, rfl⟩ := hm
  obtain ⟨l, hl, hcb⟩ := hg L E es s st hr
  obtain ⟨vs, hvs, hrel, hval⟩ := ha L E es s st a hr ha'
  refine evalExpr_call_ident (lookupValue_of_lookupVar hl) (evalArgs_pure hvs ?_)
  obtain ⟨o, c, ho, hc⟩ := hcb.closure
  refine ⟨⟨l, o, rfl, ho, .inl ⟨c, hc⟩⟩, Total.mono (hcb.call st hr.world (KeepsBut.refl st []) a vs .undefined hrel
    trivial hval) (fun v st' ⟨hv, hw', hx'⟩ => ⟨hv, Prim.okay _, hr.extendH hw' hx'⟩) (fun _ _ h => h)⟩

/-- A callback expression as the methods of `Array.prototype` call it: on every array, the
element, its index and the array. -/
def SimElemCb {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → α → Nat → β) :
    Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ ExtendsH st st' ∧ ∃ cl, v = .object cl ∧
      ∀ a (xs : Array α), ElemCallback st' cl a xs (f s), fun _ _ => False⟩ st

theorem SimCb.elem1 {α β : Type} [Prim α] [Prim β] {e : Expr} {m : σ → α → β} (h : SimCb Δ scs e m) :
    SimElemCb Δ scs e fun s x _ => m s x :=
  fun L E es s st hr => Total.mono (h L E es s st hr)
    (fun _ _ ⟨hw, hx, l, hv, hcb⟩ => ⟨hw, hx, l, hv, fun _ _ => hcb.elem1⟩) (fun _ _ h => h)

theorem SimCb.elem2 {α β : Type} [Prim α] [Prim β] {e : Expr} {m : σ → α × Number → β} (h : SimCb Δ scs e m) :
    SimElemCb Δ scs e fun s x k => m s (x, .ofNat k) :=
  fun L E es s st hr => Total.mono (h L E es s st hr)
    (fun _ _ ⟨hw, hx, l, hv, hcb⟩ => ⟨hw, hx, l, hv, fun _ _ => hcb.elem2⟩) (fun _ _ h => h)

/-- A callback expression as `reduce` calls it. -/
def SimRedCb {α β : Type} [Prim α] [Prim β] (Δ : Fn ν) (scs : List (Scope ν)) (e : Expr) (f : σ → β → α → Nat → β) :
    Prop :=
  ∀ L E es s st, RepL Δ L (E :: es) scs s st →
    Total (evalExpr · E e) ⟨fun v st' => World st' ∧ ExtendsH st st' ∧ ∃ cl, v = .object cl ∧
      ∀ a (xs : Array α), ReduceCallback st' cl a xs (f s), fun _ _ => False⟩ st

theorem SimCb.reduce2 {α β : Type} [Prim α] [Prim β] {e : Expr} {m : σ → β × α → β} (h : SimCb Δ scs e m) :
    SimRedCb Δ scs e fun s acc x _ => m s (acc, x) :=
  fun L E es s st hr => Total.mono (h L E es s st hr)
    (fun _ _ ⟨hw, hx, l, hv, hcb⟩ => ⟨hw, hx, l, hv, fun _ _ => hcb.reduce2⟩) (fun _ _ h => h)

theorem RepL.env_lt {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) : E < st.envs.size := by
  cases hr.chain with
  | fn he => exact lt_of_env? he
  | blk he _ _ => exact lt_of_env? he

/-- An arrow function expression: the closure it creates of the current environment implements
the callback model `m` of the state, which a certificate gives from facts `P` of the state and
the environment that later worlds keep. -/
theorem simCb_arrow {α β : Type} [Args α] [Prim β] {ps : List Pattern} {r : Option Pattern} {b : List Stmt}
    {P : σ → State → EnvLoc → Prop} {m : σ → α → β}
    (hP : ∀ L E es s st, RepL Δ L (E :: es) scs s st → P s st E)
    (hPx : ∀ s st st' E, E < st.envs.size → P s st E → Extends st st' → P s st' E)
    (hcert : ∀ s st E l o, World st → P s st E → st.obj? l = some o →
      o.kind = .closure { code := .function (.mk none ps r b .arrow), env := E, kind := .arrow, homeObject := none } →
      Callback st [] l (m s)) :
    SimCb Δ scs (.function (.mk none ps r b .arrow)) m := by
  intro L E es s st hr
  have hE := hr.env_lt
  refine evalExpr_arrow ⟨World.pushArrow hr.world hE, ExtendsH.pushObj _, _, rfl, ?_⟩
  exact hcert s _ E _ (arrowFunctionObj (.mk none ps r b .arrow) E st.intrinsics.functionPrototype)
    (World.pushArrow hr.world hE) (hPx s st _ E hE (hP L E es s st hr) (Extends.pushObj _))
    (by simp [State.obj?]) rfl

/-- An arrow function expression passed to a function: as `simCb_arrow`, with the closure at a
new location. -/
theorem simCb_arrow_fresh {α β : Type} [Args α] [Prim β] {ps : List Pattern} {r : Option Pattern} {b : List Stmt}
    {P : σ → State → EnvLoc → Prop} {m : σ → α → β}
    (hP : ∀ L E es s st, RepL Δ L (E :: es) scs s st → P s st E)
    (hPx : ∀ s st st' E, E < st.envs.size → P s st E → Extends st st' → P s st' E)
    (hcert : ∀ s st E l o, World st → P s st E → st.obj? l = some o →
      o.kind = .closure { code := .function (.mk none ps r b .arrow), env := E, kind := .arrow, homeObject := none } →
      Callback st [] l (m s)) :
    ∀ L E es s st, RepL Δ L (E :: es) scs s st →
      Total (evalExpr · E (.function (.mk none ps r b .arrow))) ⟨fun v st' => World st' ∧ ExtendsH st st' ∧
        ∃ l, v = .object l ∧ st.objs.size ≤ l ∧ Callback st' [] l (m s), fun _ _ => False⟩ st := by
  intro L E es s st hr
  have hE := hr.env_lt
  refine evalExpr_arrow ⟨World.pushArrow hr.world hE, ExtendsH.pushObj _, _, rfl, Nat.le_refl _, ?_⟩
  exact hcert s _ E _ (arrowFunctionObj (.mk none ps r b .arrow) E st.intrinsics.functionPrototype)
    (World.pushArrow hr.world hE) (hPx s st _ E hE (hP L E es s st hr) (Extends.pushObj _))
    (by simp [State.obj?]) rfl

/-! ### Methods of arrays -/

theorem simObj_filter {α : Type} [Prim α] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → Bool}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimObj Δ scs (.call (.member e "filter") [.expr cb]) (fun s => (fa s).map fun a => filterI a (fc s)) false := by
  intro L E es s st r hr hm
  obtain ⟨a, hfa, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod (name := "filter") (by decide) hr.world
    (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd findBuiltin_array_filter ?_
  refine ArgsK.evalArgs (argsK_eff (Total.mono (hcb L E es s st hr)
    (fun v st1 ⟨hw1, hx1, cl, hv, hcl⟩ => ⟨hw1, hx1.toExtends, hx1.host, argsK_nil hw1 ⟨hx1, ?_⟩⟩) (fun _ _ h => h)))
  subst hv
  refine Total.mono (total_filter hw1 (hd.kept hx1.kept) (hcl l a) [] trivial)
    (fun v st2 ⟨hv, hd2, hw2, hx2⟩ => ⟨hw2, (hx1.trans hx2).toExtends, (hx1.trans hx2).host, _, hv, hd2, .inl hx1.objs_size⟩) (fun _ _ h => h)

theorem simObj_map {α β : Type} [Prim α] [Prim β] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → β}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimObj Δ scs (.call (.member e "map") [.expr cb]) (fun s => (fa s).map fun a => mapI a (fc s)) false := by
  intro L E es s st r hr hm
  obtain ⟨a, hfa, rfl⟩ := Option.map_eq_some_iff.1 hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod (name := "map") (by decide) hr.world
    (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd findBuiltin_array_map ?_
  refine ArgsK.evalArgs (argsK_eff (Total.mono (hcb L E es s st hr)
    (fun v st1 ⟨hw1, hx1, cl, hv, hcl⟩ => ⟨hw1, hx1.toExtends, hx1.host, argsK_nil hw1 ⟨hx1, ?_⟩⟩) (fun _ _ h => h)))
  subst hv
  refine Total.mono (total_map hw1 (hd.kept hx1.kept) (hcl l a) [] trivial)
    (fun v st2 ⟨hv, hd2, hw2, hx2⟩ => ⟨hw2, (hx1.trans hx2).toExtends, (hx1.trans hx2).host, _, hv, hd2, .inl hx1.objs_size⟩) (fun _ _ h => h)

/-- A method with a callback whose result is a scalar and which keeps the shallow state. -/
theorem simE_elemMethod {α β γ : Type} [Prim α] [Prim β] [Enc γ] {e cb : Expr} {name : String} {b : Builtin}
    (hn : name ∈ arrayMethodNames) (hb : findBuiltin ("Array.prototype." ++ name) = some b)
    {g : Array α → (α → Nat → β) → γ}
    (hrun : ∀ st l cl (xs : Array α) (f : α → Nat → β), World st → DenseArray st l (xs.toList.map Enc.enc) →
      ElemCallback st cl l xs f →
      Total (fun k => b.call k (callFunction k) (.object l) [.object cl])
        ⟨fun v st' => v = Enc.enc (g xs f) ∧ World st' ∧ ExtendsH st st', fun _ _ => False⟩ st)
    (hok : ∀ (xs : Array α) f, xs.size ≤ 2^32 - 1 → Enc.ok (g xs f))
    {fa : σ → Option (Array α)} {fc : σ → α → Nat → β} (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimE Δ scs (.call (.member e name) [.expr cb]) (fun s => ((fa s).map fun a => g a (fc s)).map fun b => (b, s)) := by
  intro L E es s st c s' hr hm
  simp only [Option.map_map, Function.comp_def, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a, hfa, rfl, rfl⟩ := hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod hn hr.world (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd hb ?_
  refine ArgsK.evalArgs (argsK_eff (Total.mono (hcb L E es s st hr)
    (fun v st1 ⟨hw1, hx1, cl, hv, hcl⟩ => ⟨hw1, hx1.toExtends, hx1.host, argsK_nil hw1 ⟨hx1, ?_⟩⟩) (fun _ _ h => h)))
  subst hv
  exact Total.mono (hrun st1 l cl a (fc s) hw1 (hd.kept hx1.kept) (hcl l a))
    (fun v st2 ⟨hv, hw2, hx2⟩ => ⟨hv, hok _ _ (by simpa using hd.length_le hr.world), hr.extendH hw2 (hx1.trans hx2)⟩)
    (fun _ _ h => h)

theorem simE_arrSome {α : Type} [Prim α] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → Bool}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimE Δ scs (.call (.member e "some") [.expr cb])
      (fun s => ((fa s).map fun a => someI a (fc s)).map fun b => (b, s)) :=
  simE_elemMethod (name := "some") (by decide) findBuiltin_array_some
    (fun _ _ _ _ _ hw hd hcb => total_some hw hd hcb [] trivial) (fun _ _ _ => trivial) ha hcb

theorem simE_arrEvery {α : Type} [Prim α] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → Bool}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimE Δ scs (.call (.member e "every") [.expr cb])
      (fun s => ((fa s).map fun a => everyI a (fc s)).map fun b => (b, s)) :=
  simE_elemMethod (name := "every") (by decide) findBuiltin_array_every
    (fun _ _ _ _ _ hw hd hcb => total_every hw hd hcb [] trivial) (fun _ _ _ => trivial) ha hcb

theorem simE_arrFind {α : Type} [Prim α] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → Bool}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimE Δ scs (.call (.member e "find") [.expr cb])
      (fun s => ((fa s).map fun a => findI a (fc s)).map fun b => (b, s)) :=
  simE_elemMethod (name := "find") (by decide) findBuiltin_array_find
    (fun _ _ _ _ _ hw hd hcb => total_find hw hd hcb [] trivial) (fun _ _ _ => trivial) ha hcb

theorem findIdxUpTo_lt {α : Type} {xs : Array α} {f : α → Nat → Bool} :
    ∀ {i k}, findIdxUpTo xs f i = some k → k < xs.size
  | 0, _, h => by simp [findIdxUpTo] at h
  | i + 1, k, h => by
    simp only [findIdxUpTo] at h
    split at h
    · rename_i k' hk'; cases h; exact findIdxUpTo_lt hk'
    · split at h
      · split at h
        · cases h; assumption
        · cases h
      · cases h

theorem findIndexI_ok {α : Type} (xs : Array α) (f : α → Nat → Bool) (h : xs.size ≤ 2^32 - 1) :
    Enc.ok (findIndexI xs f) := by
  simp only [findIndexI, findIdxI, Enc.ok]
  cases hk : findIdxUpTo xs f xs.size with
  | none => simp
  | some k => have := findIdxUpTo_lt hk; simp; omega

theorem simE_arrFindIndex {α : Type} [Prim α] {e cb : Expr} {fa : σ → Option (Array α)} {fc : σ → α → Nat → Bool}
    (ha : SimArr Δ scs e fa) (hcb : SimElemCb Δ scs cb fc) :
    SimE Δ scs (.call (.member e "findIndex") [.expr cb])
      (fun s => ((fa s).map fun a => findIndexI a (fc s)).map fun b => (b, s)) :=
  simE_elemMethod (name := "findIndex") (by decide) findBuiltin_array_findIndex
    (fun _ _ _ _ _ hw hd hcb => total_findIndex hw hd hcb [] trivial) findIndexI_ok ha hcb

theorem simE_arrReduce {α β : Type} [Prim α] [Prim β] {e cb ie : Expr} {fa : σ → Option (Array α)}
    {fc : σ → β → α → Nat → β} {fi : σ → Option β} (ha : SimArr Δ scs e fa) (hcb : SimRedCb Δ scs cb fc)
    (hi : SimPure Δ scs ie fi) :
    SimE Δ scs (.call (.member e "reduce") [.expr cb, .expr ie])
      (fun s => ((fa s).bind fun a => (fi s).map fun i => reduceI a (fc s) i).map fun b => (b, s)) := by
  intro L E es s st c s' hr hm
  simp only [Option.map_bind, Option.map_map, Function.comp_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hm
  obtain ⟨a, hfa, i, hfi, rfl, rfl⟩ := hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod (name := "reduce") (by decide) hr.world
    (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd findBuiltin_array_reduce ?_
  refine ArgsK.evalArgs (argsK_eff (Total.mono (hcb L E es s st hr)
    (fun v st1 ⟨hw1, hx1, cl, hv, hcl⟩ => ⟨hw1, hx1.toExtends, hx1.host, ?_⟩) (fun _ _ h => h)))
  subst hv
  have hr1 := hr.extendH hw1 hx1
  refine argsK_pure (hi L E es s st1 i hr1 hfi).1 (argsK_nil hw1 ⟨hx1, ?_⟩)
  exact Total.mono (total_reduce hw1 (hd.kept hx1.kept) (hcl l a) [])
    (fun v st2 ⟨hv, hw2, hx2⟩ => ⟨hv, Prim.okay _, hr.extendH hw2 (hx1.trans hx2)⟩) (fun _ _ h => h)

/-- `a.includes(v)` of an array without effects. -/
theorem simE_arrIncludes {α : Type} [Prim α] {e ve : Expr} {fa : σ → Option (Array α)} {fv : σ → Option α}
    (ha : SimArr Δ scs e fa) (hv : SimPure Δ scs ve fv) (hp : pureSyntax ve = true) :
    SimE Δ scs (.call (.member e "includes") [.expr ve])
      (fun s => ((fa s).bind fun a => (fv s).map fun v => includesA a v).map fun b => (b, s)) := by
  intro L E es s st c s' hr hm
  simp only [Option.map_bind, Option.map_map, Function.comp_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hm
  obtain ⟨a, hfa, v, hfv, rfl, rfl⟩ := hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod (name := "includes") (by decide) hr.world
    (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd findBuiltin_array_arrIncludes ?_
  refine evalArgs_pure (vs := [Enc.enc v]) (evalPureArgs_one hp (hv L E es s st v hr hfv).1) ⟨ExtendsH.refl st, ?_⟩
  exact Total.mono (total_includes hr.world hd) (fun r st' ⟨hr', hst⟩ => by subst hst; exact ⟨hr', trivial, hr⟩)
    (fun _ _ h => h)

/-- `a.indexOf(v)` of an array without effects. -/
theorem simE_arrIndexOf {α : Type} [Prim α] {e ve : Expr} {fa : σ → Option (Array α)} {fv : σ → Option α}
    (ha : SimArr Δ scs e fa) (hv : SimPure Δ scs ve fv) (hp : pureSyntax ve = true) :
    SimE Δ scs (.call (.member e "indexOf") [.expr ve])
      (fun s => ((fa s).bind fun a => (fv s).map fun v => indexOfA a v).map fun b => (b, s)) := by
  intro L E es s st c s' hr hm
  simp only [Option.map_bind, Option.map_map, Function.comp_def, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    Prod.mk.injEq] at hm
  obtain ⟨a, hfa, v, hfv, rfl, rfl⟩ := hm
  obtain ⟨l, hl, hd⟩ := ha.2 L E es s st a hr hfa
  refine evalExpr_call_arrayMethod (name := "indexOf") (by decide) hr.world
    (by rw [evalPure_eq_evalP _ ha.1]; exact hl) hd findBuiltin_array_arrIndexOf ?_
  refine evalArgs_pure (vs := [Enc.enc v]) (evalPureArgs_one hp (hv L E es s st v hr hfv).1) ⟨ExtendsH.refl st, ?_⟩
  exact Total.mono (total_indexOf hr.world hd) (fun r st' ⟨hr', hst⟩ => by
    subst hst; exact ⟨hr', findIndexI_ok _ _ (by simpa using hd.length_le hr.world), hr⟩) (fun _ _ h => h)

/-- A callback argument of a call: the closure, which implements `m` from every later world that
keeps the state of the call. -/
theorem argsK_cb {α β : Type} [Args α] [Prim β] {E : EnvLoc} {st : State} {e : Expr} {rest : List ArrayElem}
    {Q : List Value → State → Prop} {m : α → β}
    (h : Total (evalExpr · E e) ⟨fun v st1 => World st1 ∧ ExtendsH st st1 ∧ ∃ l, v = .object l ∧ Callback st1 [] l m,
      fun _ _ => False⟩ st)
    (hk : ∀ l st1, World st1 → ExtendsH st st1 → Callback st1 [] l m → ArgsK E st1 rest fun vs => Q (.object l :: vs)) :
    ArgsK E st (.expr e :: rest) Q :=
  argsK_eff (Total.mono h (fun v st1 ⟨hw1, hx1, l, hv, hcb⟩ => ⟨hw1, hx1.toExtends, hx1.host, by subst hv; exact hk l st1 hw1 hx1 hcb⟩)
    (fun _ _ h => h))

/-- `!e` of a Boolean expression with effects. -/
theorem simE_not {c : Expr} {m : σ → Option (Bool × σ)} (h : SimE Δ scs c m) :
    SimE Δ scs (.unary .not c) (fun s => (m s).map fun p => (!p.1, p.2)) := by
  intro L E es s st b s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨a, s₁⟩, ha, rfl, rfl⟩ := hm
  apply Total.of_succ
  simp only [evalExpr]
  refine Total.bind (Total.mono (h L E es s st a s₁ hr ha) (fun v st' ⟨hv, _, hr'⟩ => ?_) (fun _ _ h => h))
  show Total (fun k => unaryOp (callFunction k) .not v) _ _
  simp only [unaryOp]
  exact Total.pure ⟨by subst hv; cases a <;> rfl, trivial, hr'⟩

/-! ### Conditions -/

/-- A Boolean expression with effects that keep the shallow state, such as a callback call. -/
theorem cond_eff {c : Expr} {f : σ → Option Bool} (h : SimE Δ scs c (fun s => (f s).map fun b => (b, s))) :
    SimC Δ scs c f := by
  intro L E es s st b hr hb
  exact Total.mono (h L E es s st b s hr (by simp [hb])) (fun v st' ⟨hv, _, hr'⟩ => ⟨by simp [hv, Enc.enc, toBoolean], hr'⟩)
    (fun _ _ h => h)

/-- `throw e` leaves the modelled fragment. -/
theorem sim_throw {ρ : Type} [Ret ρ] {e : Expr} (A : List (Scope ν) → Prop) :
    Sim Δ scs (.throw e) (SM.stuck (σ := σ) (ρ := ρ)) scs A := by
  intro E es s σ' _ hns
  exact absurd rfl hns

end judgments

/-! ## Pairs of arrays as results -/

/-- A pair of arrays of primitives, as a function returns it: a new two-element array of the
arrays' objects, each allocated by the call or a parameter's. -/
instance {α : Type} [Prim α] : Ret (Array α × Array α) :=
  ⟨fun s₀ ps r v st => ∃ l la lb, v = .object l ∧ DenseArray st l [.object la, .object lb] ∧
      (Shape.toS r.1).Holds st la ∧ (Shape.toS r.2).Holds st lb ∧ s₀.objs.size ≤ l ∧
      (s₀.objs.size ≤ la ∨ la ∈ ps) ∧ (s₀.objs.size ≤ lb ∨ lb ∈ ps),
   fun _ _ _ _ _ _ hps ⟨l, la, lb, hv, hd, ha, hb, hl, hla, hlb⟩ =>
    ⟨l, la, lb, hv, hd, ha, hb, hl, hla.elim .inl (fun h => hps _ h), hlb.elim .inl (fun h => hps _ h)⟩,
   fun _ => False⟩

section pair

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- `return [x, y]` for two array variables: a new array of their objects. -/
theorem sim_return_pair {α : Type} [Prim α] {sx sy : Slot ν} (hsx : sx ∈ scs.flatten) (hix : sx.init = true)
    (hsy : sy ∈ scs.flatten) (hiy : sy.init = true) (gx gy : σ → Array α)
    (hgx : ∀ s, Vars.val s sx.var = Shape.toS (gx s)) (hgy : ∀ s, Vars.val s sy.var = Shape.toS (gy s))
    (hfx : sx.var ∉ Δ.frozenVars) (hfy : sy.var ∉ Δ.frozenVars) :
    Sim Δ scs (.return (some (.array [.expr (.ident (VarNames.name sx.var)), .expr (.ident (VarNames.name sy.var))])))
      (SM.ret (ρ := Array α × Array α) fun s => some (gx s, gy s)) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ _
  have hlx := hr.read_obj hsx hix (hgx s) (Shape.obj _)
  have hly := hr.read_obj hsy hiy (hgy s) (Shape.obj _)
  obtain ⟨hdx, -, -, hox⟩ := hr.objs sx.var ⟨sx, hsx, rfl, hix⟩ (by rw [hgx]; exact Shape.obj _)
  obtain ⟨hdy, -, -, hoy⟩ := hr.objs sy.var ⟨sy, hsy, rfl, hiy⟩ (by rw [hgy]; exact Shape.obj _)
  rw [hgx] at hdx; rw [hgy] at hdy
  have hargs : evalPureArgs st E [.expr (.ident (VarNames.name sx.var)), .expr (.ident (VarNames.name sy.var))] =
      some [.object (L sx.var), .object (L sy.var)] := by
    simp only [evalPureArgs, evalPure_eq_evalP (.ident (VarNames.name sx.var)) rfl,
      evalPure_eq_evalP (.ident (VarNames.name sy.var)) rfl, evalP, hlx, hly]; rfl
  let vals : List Value := [.object (L sx.var), .object (L sy.var)]
  have hwf : ObjWF { st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype vals) } st.objs.size
      (denseArray st.intrinsics.arrayPrototype vals) :=
    ObjWF.denseArray hr.world.arrayPrototype_lt (by simp [vals]) fun w hw => by
      simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact Nat.lt_of_lt_of_le (hdx.lt (Shape.obj _)) (by simp)
      · exact Nat.lt_of_lt_of_le (hdy.lt (Shape.obj _)) (by simp)
  have hw' := hr.world.pushObj hwf
  have hx' : ExtendsH st { st with objs := st.objs.push (denseArray st.intrinsics.arrayPrototype vals) } := ExtendsH.pushObj _
  refine evalStmt_labeled (evalLabeled_return (evalExpr_array (evalElems_pure (vs := vals) hargs ⟨by simp [vals], ?_⟩)))
  rw [literalArray_some]
  refine ⟨L, scs, rfl, hr.extendH hw' hx', st.objs.size, L sx.var, L sy.var, rfl, ?_, hdx.kept hx'.kept, hdy.kept hx'.kept,
    hr.keeps.objs_size, hox hfx, hoy hfy⟩
  simp [DenseArray, State.obj?, vals]

end pair

end JS.Shallow
