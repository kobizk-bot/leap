import JS.Logic.State

/-!
# Environment primitives

Specifications of the environment operations of the interpreter, by their outcome and final
state. `lookupBinding s env x` is name resolution (§9.4.2) as a function of the state: the
environment record that binds `x` from `env` outwards, and the binding. It follows outer
environments only to older records, which every well-formed state has.

The operations read and write only the environment records they name: `resolve` and `getBinding`
read the chain and change nothing, and `declare`, `initializeBinding` and `setBinding` write the
one record that binds the name.
-/

namespace JS.Logic

/-- The environment record that binds `x`, from `env` outwards, and the binding: resolution
through outer environments with smaller addresses. -/
def lookupBinding (s : State) (env : EnvLoc) (x : String) : Option (EnvLoc × Binding) :=
  match s.env? env with
  | none => none
  | some r =>
    match r.vars.lookup x with
    | some b => some (env, b)
    | none =>
      if r.unmodelled.contains x then none else
      match r.outer with
      | some o => if o < env then lookupBinding s o x else none
      | none => none
termination_by env

/-- The value of the initialized binding `x` resolves to from `env`. -/
def lookupVar (s : State) (env : EnvLoc) (x : String) : Option Value :=
  (lookupBinding s env x).bind (·.2.value)

/-- The value `x` has from `env` (GetBindingValue, §9.1.1.1.6 and §9.1.1.5.1): that of the
initialized binding it resolves to, or, for an import binding, which has no value of its own, that
of its target binding in an older environment record. -/
def lookupValue (s : State) (env : EnvLoc) (x : String) : Option Value :=
  match lookupBinding s env x with
  | none => none
  | some (l, b) =>
    match b.value with
    | some v => some v
    | none =>
      match (s.env? l).bind (·.indirect.lookup x) with
      | some (t, y) => if t < l then ((s.env? t).bind (·.vars.lookup y)).bind (·.value) else none
      | none => none

/-- A record's variables with the binding of `x` replaced, as `updateBinding` writes them. -/
def updateVars (vars : List (String × Binding)) (x : String) (b : Binding) :
    List (String × Binding) :=
  vars.map fun (y, b') => if y = x then (y, b) else (y, b')

/-- The state in which the binding `x` of the record `r` at `l` is `b`. -/
def writeBinding (s : State) (l : EnvLoc) (r : EnvRec) (x : String) (b : Binding) : State :=
  { s with envs := s.envs.set! l { r with vars := updateVars r.vars x b } }

@[simp] theorem writeBinding_objs {s : State} {l r x b} : (writeBinding s l r x b).objs = s.objs := rfl
@[simp] theorem writeBinding_intrinsics {s : State} {l r x b} :
    (writeBinding s l r x b).intrinsics = s.intrinsics := rfl
@[simp] theorem writeBinding_globalEnv {s : State} {l r x b} :
    (writeBinding s l r x b).globalEnv = s.globalEnv := rfl
@[simp] theorem writeBinding_obj? {s : State} {l r x b} {l' : Loc} :
    (writeBinding s l r x b).obj? l' = s.obj? l' := rfl
@[simp] theorem writeBinding_envs_size {s : State} {l r x b} :
    (writeBinding s l r x b).envs.size = s.envs.size := by simp [writeBinding]

theorem writeBinding_env? {s : State} {l r x b} {e : EnvLoc} :
    (writeBinding s l r x b).env? e =
      if l = e then (if l < s.envs.size then some { r with vars := updateVars r.vars x b } else none)
      else s.env? e := by
  rw [writeBinding, env?_setEnv]

/-! ## Loops that walk a chain -/

/-- A `for` loop whose body either finishes with a result or moves to a smaller position, without
changing the state, finishes with that result when it has more iterations than the starting
position's rank. -/
theorem run_forIn_walk {β γ : Type} (body : Nat → Option β × γ → M (ForInStep (Option β × γ)))
    (s : State) (rank : γ → Nat) (P : γ → Prop) (res : β)
    (hstep : ∀ y cur, P cur →
      run (body y (none, cur)) s = (.ok (.done (some res, cur)), s) ∨
      ∃ nxt, rank nxt < rank cur ∧ P nxt ∧
        run (body y (none, cur)) s = (.ok (.yield (none, nxt)), s)) :
    ∀ (ys : List Nat) cur, P cur → rank cur < ys.length →
      ∃ c, run (forIn ys (none, cur) body) s = (.ok (some res, c), s) := by
  intro ys
  induction ys with
  | nil => intro cur _ h; simp at h
  | cons y ys ih =>
    intro cur hp hr
    rw [List.forIn_cons, run_bind]
    rcases hstep y cur hp with h | ⟨nxt, hlt, hp', h⟩
    · rw [h]; exact ⟨cur, rfl⟩
    · rw [h]
      exact ih nxt hp' (by simp at hr; omega)

/-- `run_forIn_walk` followed by a continuation. -/
theorem run_bind_forIn_walk {β γ δ : Type}
    (body : Nat → Option β × γ → M (ForInStep (Option β × γ))) (k : Option β × γ → M δ)
    {s : State} {rank : γ → Nat} {P : γ → Prop} {res : β}
    (hstep : ∀ y cur, P cur →
      run (body y (none, cur)) s = (.ok (.done (some res, cur)), s) ∨
      ∃ nxt, rank nxt < rank cur ∧ P nxt ∧
        run (body y (none, cur)) s = (.ok (.yield (none, nxt)), s))
    (o : Except Abort δ × State) (hk : ∀ c, run (k (some res, c)) s = o)
    (ys : List Nat) (cur : γ) (hp : P cur) (hr : rank cur < ys.length) :
    run (forIn ys (none, cur) body >>= k) s = o := by
  obtain ⟨c, hc⟩ := run_forIn_walk body s rank P res hstep ys cur hp hr
  rw [run_bind_ok hc, hk]

/-! ## Name resolution -/

section

variable {s : State} {env : EnvLoc} {x : String} {l : EnvLoc} {b : Binding}

theorem lookupBinding_eq :
    lookupBinding s env x = match s.env? env with
      | none => none
      | some r =>
        match r.vars.lookup x with
        | some b => some (env, b)
        | none =>
          if r.unmodelled.contains x then none else
          match r.outer with
          | some o => if o < env then lookupBinding s o x else none
          | none => none := by
  rw [lookupBinding]

theorem lookupBinding_here {r : EnvRec} (he : s.env? env = some r) (hb : r.vars.lookup x = some b) :
    lookupBinding s env x = some (env, b) := by
  rw [lookupBinding_eq, he]; simp [hb]

theorem lookupBinding_outer {r : EnvRec} {o : EnvLoc} (he : s.env? env = some r)
    (hb : r.vars.lookup x = none) (hu : r.unmodelled.contains x = false) (ho : r.outer = some o)
    (hlt : o < env) : lookupBinding s env x = lookupBinding s o x := by
  have hu' : x ∉ r.unmodelled := by simpa using hu
  rw [lookupBinding_eq, he]; simp [hb, hu', ho, hlt]

theorem run_getEnv {r : EnvRec} (h : s.env? env = some r) : run (getEnv env) s = (.ok r, s) := by
  simp [getEnv, run_bind, h]

theorem lt_of_lookupBinding (h : lookupBinding s env x = some (l, b)) : env < s.envs.size := by
  rw [lookupBinding_eq] at h
  split at h
  · cases h
  · exact lt_of_env? (by assumption)

theorem run_resolve (h : lookupBinding s env x = some (l, b)) :
    run (resolve env x) s = (.ok l, s) := by
  rw [resolve, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine run_bind_forIn_walk (rank := id) (P := fun cur => lookupBinding s cur x = some (l, b))
    (res := l) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    rw [lookupBinding_eq] at hp
    split at hp
    · cases hp
    · rename_i r hr
      simp only [run_bind, run_getEnv hr]
      split at hp
      · rename_i b' hb
        cases hp
        left
        simp [hb]
      · rename_i hb
        split at hp
        · cases hp
        · rename_i hu
          split at hp
          · rename_i o ho
            split at hp
            · rename_i hlt
              right
              refine ⟨o, hlt, hp, ?_⟩
              simp [hb, ho, show x ∉ r.unmodelled by simpa using hu]
            · cases hp
          · cases hp
  · intro c; rfl
  · have := lt_of_lookupBinding h
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

theorem lookupBinding_record (h : lookupBinding s env x = some (l, b)) :
    ∃ r, s.env? l = some r ∧ r.vars.lookup x = some b := by
  induction env using Nat.strongRecOn with
  | _ env ih =>
    rw [lookupBinding_eq] at h
    split at h
    · cases h
    · rename_i r hr
      split at h
      · cases h; exact ⟨r, hr, by assumption⟩
      · split at h
        · cases h
        · split at h
          · split at h
            · exact ih _ (by assumption) h
            · cases h
          · cases h

theorem run_getBinding {v : Value} (h : lookupBinding s env x = some (l, b))
    (hv : b.value = some v) : run (getBinding env x) s = (.ok v, s) := by
  obtain ⟨r, hr, hb⟩ := lookupBinding_record h
  simp [getBinding, run_bind, run_resolve h, run_getEnv hr, hb, hv]

theorem lookupVar_here {r : EnvRec} (he : s.env? env = some r) (hb : r.vars.lookup x = some b) :
    lookupVar s env x = b.value := by
  simp [lookupVar, lookupBinding_here he hb]

theorem lookupVar_of_env {r : EnvRec} (he : s.env? env = some r) (hb : (r.vars.lookup x).isSome) :
    lookupVar s env x = (r.vars.lookup x).bind (·.value) := by
  cases h : r.vars.lookup x with
  | none => simp [h] at hb
  | some b => rw [lookupVar_here he h]; rfl

theorem lookupVar_outer {r : EnvRec} {o : EnvLoc} (he : s.env? env = some r)
    (hb : r.vars.lookup x = none) (hu : r.unmodelled.contains x = false) (ho : r.outer = some o)
    (hlt : o < env) : lookupVar s env x = lookupVar s o x := by
  simp [lookupVar, lookupBinding_outer he hb hu ho hlt]

theorem run_getBinding_of_lookupVar {v : Value} (h : lookupVar s env x = some v) :
    run (getBinding env x) s = (.ok v, s) := by
  simp only [lookupVar, Option.bind_eq_some_iff] at h
  obtain ⟨⟨l, b⟩, h, hv⟩ := h
  exact run_getBinding h hv

theorem lookupValue_of_lookupVar {v : Value} (h : lookupVar s env x = some v) :
    lookupValue s env x = some v := by
  simp only [lookupVar, Option.bind_eq_some_iff] at h
  obtain ⟨⟨l, b⟩, h, hv⟩ := h
  simp only at hv
  simp [lookupValue, h, hv]

theorem run_getBinding_of_lookupValue {v : Value} (h : lookupValue s env x = some v) :
    run (getBinding env x) s = (.ok v, s) := by
  unfold lookupValue at h
  split at h
  · cases h
  · rename_i l b hl
    obtain ⟨r, hr, hb⟩ := lookupBinding_record hl
    split at h
    · rename_i v' hv
      cases h
      exact run_getBinding hl hv
    · rename_i hv
      split at h
      · rename_i t y hi
        split at h
        · rw [hr] at hi
          simp only [Option.bind_some] at hi
          cases ht : s.env? t with
          | none => rw [ht] at h; cases h
          | some rt =>
            rw [ht] at h
            simp only [Option.bind_some] at h
            simp [getBinding, run_bind, run_resolve hl, run_getEnv hr, hb, hv, hi, targetBindingValue,
              run_getEnv ht, h]
        · cases h
      · cases h

theorem run_updateBinding {r : EnvRec} (he : s.env? l = some r) :
    run (updateBinding l x b) s = (.ok ⟨⟩, writeBinding s l r x b) := by
  simp [updateBinding, run_bind, run_getEnv he, setEnv, updateVars, writeBinding]

/-- SetMutableBinding of an initialized mutable binding writes the record that binds it. -/
theorem run_setBinding {r : EnvRec} {v : Value} (h : lookupBinding s env x = some (l, b))
    (hr : s.env? l = some r) (hinit : b.value.isSome) (hmut : b.mutable) :
    run (setBinding env x v) s = (.ok ⟨⟩, writeBinding s l r x { b with value := some v }) := by
  obtain ⟨r', hr', hb⟩ := lookupBinding_record h
  rw [hr] at hr'; cases hr'
  have hn : b.value ≠ none := by cases hv : b.value <;> simp_all
  simp [setBinding, run_bind, run_resolve h, run_getEnv hr, hb, hn, hmut, run_updateBinding hr]

theorem run_initializeBinding {r : EnvRec} {v : Value} (he : s.env? env = some r)
    (hb : r.vars.lookup x = some b) :
    run (initializeBinding env x v) s = (.ok ⟨⟩, writeBinding s env r x { b with value := some v }) := by
  simp [initializeBinding, run_bind, run_getEnv he, hb, run_updateBinding he]

theorem run_declare {r : EnvRec} {m : Bool} {v : Option Value} (he : s.env? env = some r)
    (hx : r.vars.lookup x = none) :
    run (declare env x m v) s = (.ok ⟨⟩,
      { s with envs := s.envs.set! env { r with vars := r.vars ++ [(x, { value := v, mutable := m })] } }) := by
  simp [declare, run_bind, run_getEnv he, hx, setEnv]

theorem run_allocEnv (r : EnvRec) :
    run (allocEnv r) s = (.ok s.envs.size, { s with envs := s.envs.push r }) := by
  simp [allocEnv, run_bind, run_map]

end

/-! ## The `this` binding -/

/-- GetThisEnvironment (§9.4.3) as a function of the state: the nearest environment record with a
`this` binding from `env` outwards, through outer environments with smaller addresses, and the
binding. -/
def thisBindingP (s : State) (env : EnvLoc) : Option (EnvLoc × ThisBinding) :=
  match s.env? env with
  | none => none
  | some r =>
    match r.thisBinding with
    | some b => some (env, b)
    | none =>
      match r.outer with
      | some o => if o < env then thisBindingP s o else none
      | none => none
termination_by env

/-- The value of `this` from `env` (ResolveThisBinding, §9.4.4). -/
def thisValueP (s : State) (env : EnvLoc) : Option Value :=
  (thisBindingP s env).bind (·.2.value)

section this

variable {s : State} {env : EnvLoc}

theorem thisBindingP_eq :
    thisBindingP s env = match s.env? env with
      | none => none
      | some r =>
        match r.thisBinding with
        | some b => some (env, b)
        | none =>
          match r.outer with
          | some o => if o < env then thisBindingP s o else none
          | none => none := by
  rw [thisBindingP]

theorem thisBindingP_here {r : EnvRec} {b : ThisBinding} (he : s.env? env = some r) (hb : r.thisBinding = some b) :
    thisBindingP s env = some (env, b) := by
  rw [thisBindingP_eq, he]; simp [hb]

theorem thisBindingP_outer {r : EnvRec} {o : EnvLoc} (he : s.env? env = some r) (hb : r.thisBinding = none)
    (ho : r.outer = some o) (hlt : o < env) : thisBindingP s env = thisBindingP s o := by
  rw [thisBindingP_eq, he]; simp [hb, ho, hlt]

theorem lt_of_thisBindingP {p : EnvLoc × ThisBinding} (h : thisBindingP s env = some p) : env < s.envs.size := by
  rw [thisBindingP_eq] at h
  split at h
  · cases h
  · exact lt_of_env? (by assumption)

theorem run_getThisEnvironment {p : EnvLoc × ThisBinding} (h : thisBindingP s env = some p) :
    run (getThisEnvironment env) s = (.ok p, s) := by
  rw [getThisEnvironment, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine run_bind_forIn_walk (rank := id) (P := fun cur => thisBindingP s cur = some p)
    (res := p) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    rw [thisBindingP_eq] at hp
    split at hp
    · cases hp
    · rename_i r hr
      simp only [run_bind, run_getEnv hr]
      split at hp
      · rename_i b hb
        cases hp
        left
        simp [hb]
      · rename_i hb
        split at hp
        · rename_i o ho
          split at hp
          · rename_i hlt
            right
            refine ⟨o, hlt, hp, ?_⟩
            simp [hb, ho]
          · cases hp
        · cases hp
  · intro c; rfl
  · have := lt_of_thisBindingP h
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

/-- The `this` binding is kept by a state that keeps the environment records. -/
theorem thisBindingP_envs {s' : State} (hx : ∀ e, e < s.envs.size → s'.env? e = s.env? e)
    {p : EnvLoc × ThisBinding} (h : thisBindingP s env = some p) : thisBindingP s' env = some p := by
  induction env using Nat.strongRecOn with
  | _ env ih =>
    have hlt := lt_of_thisBindingP h
    rw [thisBindingP_eq] at h ⊢
    rw [hx env hlt]
    cases hr : s.env? env with
    | none => rw [hr] at h; cases h
    | some r =>
      rw [hr] at h
      simp only at h ⊢
      cases hb : r.thisBinding with
      | some b => rw [hb] at h; exact h
      | none =>
        rw [hb] at h
        simp only at h ⊢
        cases ho : r.outer with
        | none => rw [ho] at h; cases h
        | some o =>
          rw [ho] at h
          simp only at h ⊢
          by_cases hlt' : o < env
          · simp only [hlt', ↓reduceIte] at h ⊢
            exact ih o hlt' h
          · simp [hlt'] at h

theorem thisValueP_envs {s' : State} (hx : ∀ e, e < s.envs.size → s'.env? e = s.env? e)
    {v : Value} (h : thisValueP s env = some v) : thisValueP s' env = some v := by
  simp only [thisValueP, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨p, hp, hv⟩ := h
  exact ⟨p, thisBindingP_envs hx hp, hv⟩

theorem run_resolveThis {v : Value} (h : thisValueP s env = some v) : run (resolveThis env) s = (.ok v, s) := by
  simp only [thisValueP, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, b⟩, hb, hv⟩ := h
  simp only at hv
  simp [resolveThis, run_bind, run_getThisEnvironment hb, ThisBinding.get, hv]

end this

end JS.Logic
