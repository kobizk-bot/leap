import JS.Logic.Methods

/-!
# Frames

The state of the body of a running call, in the terms the rules for function bodies use.
`Frame c Γ env σ` says that `σ` is a world that keeps every cell of the caller's state `c.s₀`;
that the call's function environment record `c.fenv`, allocated after `c.s₀`, binds exactly
`Γ` over the closure's environment `c.menv`; and that the code runs in `env`, which is `c.fenv`
or a chain of blocks without declarations above it. Names bound in `Γ` resolve to their
bindings there, other names as in `c.s₀` from `c.menv`.

A frame is kept by evaluation that allocates and keeps the cells of its state (`Frame.extend`),
by writes to objects allocated during the call (`Frame.setObj`) and by writes to the bindings
of `Γ` (`Frame.write`).
-/

namespace JS.Logic

open JSString (ofString)

/-- The fixed parts of a running call: the caller's state `s₀`, the function environment record
`fenv`, the closure's environment `menv` and the record's `this` binding. -/
structure Ctx where
  s₀ : State
  fenv : EnvLoc
  menv : EnvLoc
  this : ThisBinding

/-- The function environment record of the call with the bindings `Γ`. -/
def Ctx.record (c : Ctx) (Γ : List (String × Binding)) : EnvRec :=
  { vars := Γ, outer := some c.menv, thisBinding := some c.this }

/-- The environment record of a block without declarations. -/
def blockEnv (outer : EnvLoc) : EnvRec := { outer := some outer }

/-- The records from `env` down to `f` are records of blocks without declarations. -/
inductive Chain (σ : State) : EnvLoc → EnvLoc → Prop
  | refl (e : EnvLoc) : Chain σ e e
  | block {env e f : EnvLoc} : σ.env? env = some (blockEnv e) → e < env → Chain σ e f → Chain σ env f

/-- The state `σ` of the body of the call `c`, whose function environment record binds `Γ`,
running in `env`. -/
structure Frame (c : Ctx) (Γ : List (String × Binding)) (env : EnvLoc) (σ : State) : Prop where
  base : World c.s₀
  world : World σ
  ext : Extends c.s₀ σ
  fresh : c.s₀.envs.size ≤ c.fenv
  menv : c.menv < c.s₀.envs.size
  record : σ.env? c.fenv = some (c.record Γ)
  chain : Chain σ env c.fenv

/-! ## Chains -/

namespace Chain

variable {σ σ' : State} {env f : EnvLoc}

theorem le (h : Chain σ env f) : f ≤ env := by
  induction h with
  | refl => exact Nat.le_refl _
  | block _ hlt _ ih => lomega

theorem lookupBinding (h : Chain σ env f) (x : String) :
    JS.Logic.lookupBinding σ env x = JS.Logic.lookupBinding σ f x := by
  induction h with
  | refl => rfl
  | block he hlt _ ih => rw [lookupBinding_outer he rfl rfl rfl hlt, ih]

theorem lt (h : Chain σ env f) (hf : f < σ.envs.size) : env < σ.envs.size := by
  cases h with
  | refl => exact hf
  | block he => exact lt_of_env? he

/-- A chain is kept by a state that keeps its records. -/
theorem mono (h : Chain σ env f) (hk : ∀ e, f < e → e ≤ env → σ'.env? e = σ.env? e) : Chain σ' env f := by
  induction h with
  | refl => exact .refl _
  | @block env e f he hlt hc ih =>
    exact .block ((hk env (by have := hc.le; lomega) (Nat.le_refl _)).trans he) hlt
      (ih fun e' h1 h2 => hk e' h1 (by lomega))

end Chain

/-! ## Name resolution in a frame -/

/-- Name resolution from a record that the caller's state has is resolution in that state. -/
theorem lookupBinding_old {s₀ σ : State} (hx : Extends s₀ σ) {e : EnvLoc} (he : e < s₀.envs.size)
    (x : String) : lookupBinding σ e x = lookupBinding s₀ e x := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    rw [lookupBinding_eq, lookupBinding_eq, hx.env e he]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i o _
            split
            · rename_i hlt; exact ih o hlt (by lomega)
            · rfl
          · rfl

namespace Frame

variable {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ σ' : State}

theorem fenv_lt (h : Frame c Γ env σ) : c.fenv < σ.envs.size := lt_of_env? h.record

theorem env_lt (h : Frame c Γ env σ) : env < σ.envs.size := h.chain.lt h.fenv_lt

theorem menv_lt_fenv (h : Frame c Γ env σ) : c.menv < c.fenv := Nat.lt_of_lt_of_le h.menv h.fresh

/-- A name bound in the function environment record resolves to its binding there. -/
theorem lookupBinding_local (h : Frame c Γ env σ) {x : String} {b : Binding}
    (hx : Γ.lookup x = some b) : lookupBinding σ env x = some (c.fenv, b) := by
  rw [h.chain.lookupBinding]
  exact lookupBinding_here h.record hx

theorem lookupVar_local (h : Frame c Γ env σ) {x : String} {b : Binding}
    (hx : Γ.lookup x = some b) : lookupVar σ env x = b.value := by
  simp [lookupVar, h.lookupBinding_local hx]

/-- The value of an initialized binding of the function environment record. -/
theorem var (h : Frame c Γ env σ) {x : String} {v : Value}
    (hx : (Γ.lookup x).bind (·.value) = some v) : lookupVar σ env x = some v := by
  cases hb : Γ.lookup x with
  | none => simp [hb] at hx
  | some b => rw [h.lookupVar_local hb]; simpa [hb] using hx

/-- A name the function environment record does not bind resolves as in the caller's state. -/
theorem lookupVar_outer (h : Frame c Γ env σ) {x : String} (hx : Γ.lookup x = none) :
    lookupVar σ env x = lookupVar c.s₀ c.menv x := by
  simp only [lookupVar]
  rw [h.chain.lookupBinding, lookupBinding_outer h.record hx rfl rfl h.menv_lt_fenv,
    lookupBinding_old h.ext h.menv]

theorem globalEnv_lt (h : Frame c Γ env σ) : c.s₀.globalEnv < c.s₀.envs.size := by
  obtain ⟨g, -, -, -, hg, -⟩ := h.base.realm.math
  exact lt_of_env? hg

theorem fenv_ne_global (h : Frame c Γ env σ) : c.fenv ≠ σ.globalEnv := by
  rw [h.ext.globalEnv]; have := h.globalEnv_lt; have := h.fresh; lomega

/-! ## Keeping a frame -/

/-- A later world that keeps every cell is a state of the frame. -/
theorem extend (h : Frame c Γ env σ) (hw : World σ') (hx : Extends σ σ') : Frame c Γ env σ' :=
  ⟨h.base, hw, h.ext.trans hx, h.fresh, h.menv, (hx.env _ h.fenv_lt).trans h.record,
    h.chain.mono fun e _ he => hx.env e (Nat.lt_of_le_of_lt he h.env_lt)⟩

/-- Allocating a well-formed object. -/
theorem alloc (h : Frame c Γ env σ) {o : Obj} (ho : ObjWF { σ with objs := σ.objs.push o } σ.objs.size o) :
    Frame c Γ env { σ with objs := σ.objs.push o } :=
  h.extend (h.world.pushObj ho) (Extends.pushObj o)

/-- Writing a well-formed object allocated during the call. -/
theorem setObj (h : Frame c Γ env σ) {l : Loc} {o : Obj} (hl : c.s₀.objs.size ≤ l) (ho : ObjWF σ l o) :
    Frame c Γ env { σ with objs := σ.objs.set! l o } := by
  obtain ⟨hw, hx⟩ := World.setObj h.base h.ext h.world.cells hl ho
  exact ⟨h.base, hw, hx, h.fresh, h.menv, h.record, h.chain.mono fun _ _ _ => rfl⟩

/-- Writing a binding of the function environment record. -/
theorem write (h : Frame c Γ env σ) {x : String} {b : Binding} (hv : ∀ v, b.value = some v → v.Valid σ) :
    Frame c (updateVars Γ x b) env (writeBinding σ c.fenv (c.record Γ) x b) := by
  obtain ⟨hw, hx⟩ := World.write h.base h.ext h.world.cells h.fresh h.record hv
  refine ⟨h.base, hw, hx, h.fresh, h.menv, ?_, h.chain.mono fun e he _ => ?_⟩
  · rw [writeBinding_env?]; simp [h.fenv_lt]; rfl
  · rw [writeBinding_env?]; simp [Nat.ne_of_lt he]

/-- Entering a block without declarations. -/
theorem block (h : Frame c Γ env σ) :
    Frame c Γ σ.envs.size { σ with envs := σ.envs.push (blockEnv env) } := by
  have hlt := h.env_lt
  refine ⟨h.base, h.world.pushEnv ⟨fun o ho => by cases ho; exact hlt, fun _ h => (by cases h),
    fun _ h => (by cases h)⟩, h.ext.trans (Extends.pushEnv _), h.fresh, h.menv, ?_, ?_⟩
  · rw [env?_pushEnv]; simp [Nat.ne_of_lt h.fenv_lt]; exact h.record
  · refine .block (by simp) hlt (h.chain.mono fun e _ he => ?_)
    rw [env?_pushEnv]; simp [Nat.ne_of_lt (Nat.lt_of_le_of_lt he hlt)]

/-- After the blocks it runs in complete, the body continues in the function environment
record. -/
theorem top (h : Frame c Γ env σ) : Frame c Γ c.fenv σ :=
  ⟨h.base, h.world, h.ext, h.fresh, h.menv, h.record, .refl _⟩

/-- A frame whose bindings are given by an equal list. -/
theorem congr (h : Frame c Γ env σ) {Γ' : List (String × Binding)} (e : Γ = Γ') : Frame c Γ' env σ :=
  e ▸ h

end Frame

/-! ## Entering a call -/

/-- The context of a call of the closure `cl` at `l` with the `this` value `thisV` from `s`. -/
def Ctx.call (s : State) (cl : Closure) (l : Loc) (thisV : Value) : Ctx :=
  ⟨s, s.envs.size, cl.env, { value := some thisV, functionObject := some l, newTarget := .undefined }⟩

@[simp] theorem Ctx.call_s₀ {s : State} {cl : Closure} {l : Loc} {thisV : Value} :
    (Ctx.call s cl l thisV).s₀ = s := rfl
/-- The bindings of the function environment record when the body of a simple function starts:
the arguments object at `argsL`, the parameters and the uninitialized lexical declarations. -/
def bodyVars (argsL : Loc) (names : List String) (args : List Value) (lex : List (String × Bool)) :
    List (String × Binding) :=
  [("arguments", ⟨some (.object argsL), false⟩)] ++ paramBindings names args ++
    lex.map fun p => (p.1, ⟨none, p.2⟩)

/-- A call of a simple function from a world: its body runs in a frame of the call whose
function environment record binds the arguments object, the parameters and the body's lexical
declarations. -/
theorem callFunction_frame {s : State} {l : Loc} {o : Obj} {cl : Closure} {names : List String}
    {body : List Stmt} {thisV : Value} {args : List Value} {Q : Post Value} (hw : World s)
    (ho : s.obj? l = some o) (hk : o.kind = .closure cl) (hc : SimpleCall cl names body)
    (hthis : thisV.Valid s) (hargs : ∀ a ∈ args, a.Valid s)
    (h : ∀ σ, Frame (Ctx.call s cl l thisV) (bodyVars s.objs.size names args (lexicalNames body))
      s.envs.size σ → σ.host = s.host → Total (evalStmts · s.envs.size body) (StmtPost.ofCall Q).post σ) :
    Total (callFunction · (.object l) thisV args) Q s := by
  refine callFunction_closure ho hk hc (h _ ?_ rfl)
  have hA := ObjWF.argumentsObj (s := { s with objs := s.objs.push (argumentsObj s.intrinsics args) })
    (args := args) (i := s.intrinsics) (l := s.objs.size)
    (hw.realm.objectPrototype.elim fun _ h => lt_of_obj? h.1)
    (by simpa using Nat.lt_succ_of_lt hw.realm.arrayValues)
    (by simpa using Nat.lt_succ_of_lt hw.realm.throwTypeError)
    (fun a ha => (hargs a ha).mono (by simp))
  have hw1 := hw.pushObj (o := argumentsObj s.intrinsics args) hA
  have hR := EnvWF.callEnvRec (s := { s with objs := s.objs.push (argumentsObj s.intrinsics args) })
    (c := cl) (l := l) (thisV := thisV) (argsL := s.objs.size) (names := names) (args := args)
    (lex := lexicalNames body) (hw.closure_env ho hk) (by simpa using Nat.lt_succ_of_lt (lt_of_obj? ho))
    (hthis.mono (by simp)) (by simp) (fun a ha => (hargs a ha).mono (by simp))
  have hw2 := hw1.pushEnv hR
  exact ⟨hw, hw2, (Extends.pushObj _).trans (Extends.pushEnv _), Nat.le_refl _,
    hw.closure_env ho hk, by simp [State.env?, Ctx.call, Ctx.record, callEnvRec, bodyVars], .refl _⟩

/-! ## Declarations -/

section decls

variable {c : Ctx} {Γ : List (String × Binding)} {σ : State} {Q : StmtPost}

theorem Kept.write {s s' : State} (h : Kept s s') {l : EnvLoc} (hl : l ≠ s.globalEnv) (r : EnvRec)
    (x : String) (b : Binding) : Kept s (writeBinding s' l r x b) :=
  h.setEnv hl _

theorem run_allocArray {s : State} {vals : List Value} (h : vals.length ≤ 2^32 - 1) :
    run (allocArray vals) s =
      (.ok s.objs.size, { s with objs := s.objs.push (denseArray s.intrinsics.arrayPrototype vals) }) := by
  simp [allocArray, intrinsics, run_bind, run_allocObj, zipIdx_denseProps, denseArray, arrayPrefix,
    show ¬ vals.length > 4294967295 by omega]

/-- An iteration is kept by a write of a binding of another record than the global one. -/
theorem Iterating.write {s₀ σ : State} {r : IteratorRecord} {l : Loc} {vals : List Value} {i : Nat}
    (h : Iterating s₀ σ r l vals i) {e : EnvLoc} {R : EnvRec} {x : String} {b : Binding}
    (he : σ.env? e = some R) (hg : e ≠ s₀.globalEnv) (hv : ∀ v, b.value = some v → v.Valid σ) :
    Iterating s₀ (writeBinding σ e R x b) r l vals i :=
  ⟨h.base, h.kept.write hg _ _ _, h.cells.write he hv, h.fresh, h.iter, h.array, h.next, h.le⟩

theorem Extends.of_kept {s₀ σ σ' : State} (hx : Extends s₀ σ) (hk : Kept σ σ')
    (hs : σ.envs.size ≤ σ'.envs.size) (he : ∀ e, e < s₀.envs.size → σ'.env? e = σ.env? e) :
    Extends s₀ σ' :=
  ⟨Nat.le_trans hx.objs_size hk.objs_size, Nat.le_trans hx.envs_size hs,
   fun l hl => (hk.obj l (Nat.lt_of_lt_of_le hl hx.objs_size)).trans (hx.obj l hl),
   fun e h => (he e h).trans (hx.env e h), hk.intrinsics.trans hx.intrinsics,
   hk.globalEnv.trans hx.globalEnv⟩

end decls

/-! ## Expressions and statements in a frame -/

section frame

variable {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}

/-- An array literal in a frame whose elements evaluate to the values `ws`: a new dense array, in a
later state of the frame. -/
theorem Frame.array {elems : List ArrayElem} {Q : Post Value} (_ : Frame c Γ env σ)
    (h : Total (evalElems · env elems) ⟨fun vals σ1 => ∃ ws, vals = ws.map some ∧
      Frame c Γ env σ1 ∧ (∀ w ∈ ws, w.Valid σ1) ∧ ws.length ≤ 2^32 - 1 ∧
      ∀ σ2, Frame c Γ env σ2 → Kept σ1 σ2 → DenseArray σ2 σ1.objs.size ws →
        Q.ok (.object σ1.objs.size) σ2, Q.throw⟩ σ) :
    Total (evalExpr · env (.array elems)) Q σ := by
  refine evalExpr_array (Total.mono h (fun vals σ1 ⟨ws, hvals, hF, hws, hlen, hk⟩ => ?_) (fun _ _ h => h))
  refine ⟨by rw [hvals, List.length_map]; exact hlen, ?_⟩
  rw [hvals, literalArray_some]
  refine hk _ (hF.alloc (ObjWF.denseArray hF.world.arrayPrototype_lt hlen
    fun w hw => (hws w hw).mono (by simp))) (Extends.pushObj _).kept ?_
  simp [DenseArray, State.obj?]

/-- `a.push(x);` on a dense array allocated during the call. -/
theorem Frame.push {objE argE : Expr} {l : Loc} {vals : List Value} {v : Value} {Q : StmtPost}
    (hF : Frame c Γ env σ) (hobj : evalPure σ env objE = some (.object l)) (hd : DenseArray σ l vals)
    (hl : c.s₀.objs.size ≤ l) (harg : evalPure σ env argE = some v) (hv : v.Valid σ)
    (hs : vals.length < 2^32 - 1)
    (hk : ∀ σ', Frame c Γ env σ' → DenseArray σ' l (vals ++ [v]) →
      (∀ l', l' ≠ l → σ'.obj? l' = σ.obj? l') → Q.normal σ') :
    Total (evalStmt · env (.expr (.call (.member objE "push") [.expr argE]))) Q.post σ := by
  have hw := hF.world
  refine evalStmt_labeled (evalLabeled_expr (evalExpr_call_push hw hobj hd harg hs ?_))
  have ho : ObjWF σ l (denseArray σ.intrinsics.arrayPrototype (vals ++ [v])) :=
    ObjWF.denseArray (hd.proto_lt hw) (by simp; lomega) fun w hw' => by
      simp only [List.mem_append, List.mem_singleton] at hw'
      rcases hw' with hw' | rfl
      · exact hd.valid hw w hw'
      · exact hv
  refine hk _ (hF.setObj hl ho) ?_ fun l' hl' => ?_
  · simp [DenseArray, hd.lt]
  · simp [Ne.symm hl']

/-- `x++`, `x--`, `++x` and `--x` on a mutable binding of the function environment record that
holds a Number. -/
theorem Frame.update {x : String} {n : Number} {increment pre : Bool} {Q : Post Value}
    (hF : Frame c Γ env σ) (hx : Γ.lookup x = some ⟨some (.number n), true⟩)
    (hk : ∀ σ', Frame c (updateVars Γ x
        ⟨some (.number (if increment then Number.add n (.ofNat 1) else Number.sub n (.ofNat 1))), true⟩)
        env σ' → Kept σ σ' →
      Q.ok (.number (if pre then (if increment then Number.add n (.ofNat 1)
        else Number.sub n (.ofNat 1)) else n)) σ') :
    Total (evalExpr · env (.update increment pre (.ident x))) Q σ :=
  evalExpr_update_ident (hF.lookupBinding_local hx) hF.record rfl rfl
    (hk _ (hF.write fun _ h => by cases h; trivial) ((Kept.refl σ).write hF.fenv_ne_global _ _ _))

/-- A spread element over a dense array in a frame. -/
theorem Frame.spread {e : Expr} {rest : List ArrayElem} {Q : Post (List (Option Value))}
    (_ : Frame c Γ env σ) (h : Total (evalExpr · env e)
      ⟨fun v σ1 => ∃ l vals, v = .object l ∧ Frame c Γ env σ1 ∧ DenseArray σ1 l vals ∧
        ∀ σ2, Frame c Γ env σ2 → Kept σ1 σ2 →
          Total (evalElems · env rest) ⟨fun vs => Q.ok (vals.map some ++ vs), Q.throw⟩ σ2,
       Q.throw⟩ σ) :
    Total (evalElems · env (.spread e :: rest)) Q σ :=
  evalElems_spread (Total.mono h (fun _ _ ⟨l, vals, hv, hF1, hd, hk⟩ =>
    ⟨l, vals, hv, hF1.world, hd, fun σ2 hw2 hx2 _ => hk σ2 (hF1.extend hw2 hx2) hx2.kept⟩)
    (fun _ _ h => h))

/-- `a.slice(…)` with safe natural arguments on a dense array in a frame: a new dense array. -/
theorem Frame.slice {obj : Expr} {args : List ArrayElem} {l : Loc} {vals vs : List Value}
    {a stop : Nat} {Q : Post Value} (hF : Frame c Γ env σ)
    (hobj : evalPure σ env obj = some (.object l)) (hd : DenseArray σ l vals)
    (hargs : evalPureArgs σ env args = some vs)
    (ha0 : arg vs 0 = .number (.ofNat a)) (ha' : a ≤ 2^53)
    (hstop : (arg vs 1 = .undefined ∧ stop = vals.length) ∨
      ∃ b, arg vs 1 = .number (.ofNat b) ∧ b ≤ 2^53 ∧ stop = min b vals.length)
    (hk : ∀ σ', Frame c Γ env σ' → Kept σ σ' →
      DenseArray σ' σ.objs.size ((vals.drop (min a vals.length)).take (stop - min a vals.length)) →
      Q.ok (.object σ.objs.size) σ') :
    Total (evalExpr · env (.call (.member obj "slice") args)) Q σ := by
  have hw := hF.world
  refine evalExpr_call_slice hw hobj hd hargs ha0 ha' hstop (hk _ (hF.alloc (ObjWF.denseArray
    hw.arrayPrototype_lt (by have := hd.length_le hw; simp; lomega) fun w hw' => ?_))
    (Extends.pushObj _).kept (by simp [DenseArray, State.obj?]))
  exact (hd.valid hw w (List.mem_of_mem_drop (List.mem_of_mem_take hw'))).mono (by simp)

end frame

/-! ## Calls that return arrays of Numbers -/

/-- The postcondition of a call that returns an array of the Numbers `ys` and throws nothing:
the final state is a world that keeps every cell of `s`, and the returned array satisfies
`fresh`. -/
def ReturnsNumbers (s : State) (ys : Array Number) (fresh : Loc → Prop) : Post Value :=
  ⟨fun v s' => ∃ out, v = .object out ∧ DenseNumbers s' out ys ∧ fresh out ∧ World s' ∧
    Extends s s', fun _ _ => False⟩

/-- A total call with `ReturnsNumbers` has, for all fuel above some bound, exactly this outcome. -/
theorem Total.returnsNumbers {c : Nat → M Value} {s s₀ : State} {ys : Array Number}
    {fresh : Loc → Prop} (h : Total c (ReturnsNumbers s₀ ys fresh) s) :
    ∃ k₀ out s', (∀ k, k₀ ≤ k → run (c k) s = (.ok (.object out), s')) ∧
      DenseNumbers s' out ys ∧ fresh out ∧ World s' ∧ Extends s₀ s' := by
  obtain ⟨k₀, ⟨r, s'⟩, hk, hq⟩ := h.converges
  rcases r with e | v
  · cases e <;> cases hq
  · obtain ⟨out, rfl, hd, hf, hw, hx⟩ := hq
    exact ⟨k₀, out, s', hk, hd, hf, hw, hx⟩

/-- Returning an array of Numbers from the body of a call. -/
theorem Frame.returnsNumbers {c : Ctx} {Γ : List (String × Binding)} {env : EnvLoc} {σ : State}
    {ys : Array Number} {fresh : Loc → Prop} {out : Loc} (hF : Frame c Γ env σ)
    (hd : DenseNumbers σ out ys) (hf : fresh out) :
    (StmtPost.ofCall (ReturnsNumbers c.s₀ ys fresh)).ret (.object out) σ :=
  ⟨out, rfl, hd, hf, hF.world, hF.ext⟩

/-- The object at `l` is a closure of the function `f`, of kind `normal`, over the environment
record `env`. -/
def ClosureAt (s : State) (l : Loc) (f : Function) (env : EnvLoc) : Prop :=
  ∃ o c, s.obj? l = some o ∧ o.kind = .closure c ∧ c.code = .function f ∧ c.env = env ∧
    c.kind = .normal

theorem ClosureAt.kept {s s' : State} {l : Loc} {f : Function} {env : EnvLoc}
    (hx : Kept s s') (h : ClosureAt s l f env) : ClosureAt s' l f env := by
  obtain ⟨o, c, ho, hk, hc, he, hkind⟩ := h
  exact ⟨o, c, (hx.obj l (lt_of_obj? ho)).trans ho, hk, hc, he, hkind⟩

theorem ClosureAt.callable {s : State} {l : Loc} {f : Function} {env : EnvLoc}
    (h : ClosureAt s l f env) : Callable s (.object l) := by
  obtain ⟨o, c, ho, hk, _⟩ := h
  exact ⟨l, o, rfl, ho, Or.inl ⟨c, hk⟩⟩

end JS.Logic
