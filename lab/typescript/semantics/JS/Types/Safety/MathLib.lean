import JS.Types.Safety.FirstOrder

/-!
# Primitive global contracts

The admitted `Math` methods and callable globals satisfy their contracts against their
implementations without executing user code or changing the state.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_pure run_throw)

/-- A call of a built-in function object runs the built-in's implementation. -/
theorem run_callFunction_builtin {k : Nat} {l : Loc} {o : Obj} {name : String} {b : Builtin}
    {thisV : Value} {args : List Value} {s : State} (ho : s.obj? l = some o)
    (hk : o.kind = .builtin name) (hb : findBuiltin name = some b) :
    run (callFunction (k + 1) (.object l) thisV args) s =
      run (b.call k (callFunction k) thisV args) s := by
  simp [callFunction, run_bind, run_getObj ho, hk, hb]

/-- A call that changes nothing and returns a valid value of the type. -/
theorem CallOutcome.unchanged {W : StoreTy} {s : State} {v : Value} {τ : Ty} (hs : StoreOK W s)
    (hv : ValueHasType W v τ) (hvv : v.Valid s) :
    CallOutcome W s τ (.ok v, s) ∧ KeepsClosures s (.ok v, s) :=
  ⟨⟨W, WorldExtends.refl W, ⟨fun _ _ h h' => (by rw [h] at h'; cases h'), fun _ _ h h' => (by
    rw [h] at h'; cases h')⟩, hs, Preserves.refl W s, fun _ _ _ _ e e' _ _ _ he he' => (by
    rw [he] at he'; cases he'; rfl), hv, hvv⟩, fun _ o _ h hk => ⟨o, h, hk⟩⟩

/-- A call that changes nothing and returns a Number. -/
theorem CallOutcome.number {W : StoreTy} {s : State} {n : Number} (hs : StoreOK W s) :
    CallOutcome W s .number (.ok (.number n), s) ∧ KeepsClosures s (.ok (.number n), s) :=
  CallOutcome.unchanged hs ⟨_, rfl⟩ trivial

/-- A call out of fuel creates no closures. -/
theorem KeepsClosures.self {s : State} {a : Abort} : KeepsClosures s (.error a, s) :=
  fun _ o _ h hk => ⟨o, h, hk⟩

/-- The arguments of `(x: number) => number`: a Number first. -/
theorem ArgsHaveTypes.first_number {W : StoreTy} {args : List Value}
    (h : ArgsHaveTypes W args [.number] none) : ∃ n rest, args = .number n :: rest := by
  cases args with
  | nil => exact absurd (h .number (by simp)) (by simp [ValueHasType])
  | cons v vs =>
    obtain ⟨⟨n, rfl⟩, _⟩ := h
    exact ⟨n, vs, rfl⟩

/-- The arguments of `(...rest: number[]) => number`: Numbers. -/
theorem ArgsHaveTypes.all_number {W : StoreTy} :
    ∀ {args : List Value}, ArgsHaveTypes W args [] (some .number) → ∀ v ∈ args, ∃ n, v = .number n
  | [], _, v, hv => by simp at hv
  | a :: as, h, v, hv => by
    obtain ⟨ha, hrest⟩ := h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ha
    · exact ArgsHaveTypes.all_number hrest v hv

theorem typed_fn_nil {σ : List (String × Ty)} (h : σ.map (·.1) = []) : σ = [] :=
  List.eq_nil_of_map_eq_nil h

set_option maxRecDepth 100000 in
theorem findBuiltin_exactUnary {name : String}
    (h : name ∈ ["abs", "floor", "ceil", "round", "trunc", "sign"]) :
    findBuiltin ("Math." ++ name) = some { name := "Math." ++ name, call := fun _ => Builtins.Math.exactUnary name } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- `Math.abs`, `floor`, `ceil`, `round`, `trunc` and `sign`. -/
theorem builtinOK_exactUnary {name : String}
    (h : name ∈ ["abs", "floor", "ceil", "round", "trunc", "sign"]) :
    BuiltinOK ("Math." ++ name) numberFn := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ hargs _
  simp only [numberFn, Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [List.map_cons, List.map_nil, Ty.subst_nil, Option.map_none] at hargs ⊢
  obtain ⟨n, vs, rfl⟩ := hargs.first_number
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .number (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s)
    rw [run_callFunction_builtin ho hk (findBuiltin_exactUnary h)]
    simp only [Builtins.Math.exactUnary, run_bind, toNumber, arg, List.getD_cons_zero, run_pure]
    exact CallOutcome.number hs

theorem run_forIn_numbers {call : CallFn} {s : State} :
    ∀ {args : List Value} {acc : List Number}, (∀ v ∈ args, ∃ n, v = .number n) →
    ∃ r, run (forIn (m := M) args acc fun v (r : List Number) => do
        pure (ForInStep.yield (r ++ [← toNumber call v]))) s = (.ok r, s)
  | [], acc, _ => ⟨acc, rfl⟩
  | v :: vs, acc, h => by
    obtain ⟨n, rfl⟩ := h v (by simp)
    rw [List.forIn_cons, run_bind]
    have hb : run (do pure (ForInStep.yield (acc ++ [← toNumber call (.number n)])) : M _) s =
        (.ok (.yield (acc ++ [n])), s) := rfl
    rw [hb]
    exact run_forIn_numbers (fun w hw => h w (by simp [hw]))

/-- A loop whose steps run no code and keep an invariant ends with the invariant. -/
theorem run_forIn_inv {α β : Type} {s : State} (P : β → Prop) (f : α → β → M (ForInStep β))
    (h : ∀ x acc, P acc → ∃ r, run (f x acc) s = (.ok r, s) ∧ P r.value) :
    ∀ (xs : List α) (init : β), P init → ∃ r, run (forIn xs init f) s = (.ok r, s) ∧ P r
  | [], init, hi => ⟨init, rfl, hi⟩
  | x :: xs, init, hi => by
    rw [List.forIn_cons, run_bind]
    obtain ⟨r, hr, hp⟩ := h x init hi
    rw [hr]
    cases r with
    | done b => exact ⟨b, rfl, hp⟩
    | yield b => exact run_forIn_inv P f h xs b hp

theorem run_ite_yield {β : Type} {s : State} (c d : Bool) (a a' a'' : β) :
    run (if c = true then pure (ForInStep.yield (none, a))
      else if d = true then pure (ForInStep.yield (none, a'))
      else pure (ForInStep.yield (none, a'')) : M (ForInStep (Option Value × β))) s =
      (.ok (.yield (none, if c then a else if d then a' else a'')), s) := by
  cases c <;> cases d <;> rfl

/-- `run_forIn_inv` followed by a continuation. -/
theorem forIn_then {α β γ : Type} {s : State} (P : β → Prop) {f : α → β → M (ForInStep β)}
    {xs : List α} {init : β} {k : β → M γ} {Q : Except Abort γ × State → Prop}
    (h : ∀ x acc, P acc → ∃ r, run (f x acc) s = (.ok r, s) ∧ P r.value) (hi : P init)
    (hk : ∀ r, P r → Q (run (k r) s)) :
    Q (match run (forIn xs init f) s with
      | (.ok a, s') => run (k a) s'
      | (.error e, s') => (.error e, s')) := by
  obtain ⟨r, hr, hp⟩ := run_forIn_inv P f h xs init hi
  rw [hr]
  exact hk r hp

set_option maxRecDepth 100000 in
theorem findBuiltin_extremum (b : Bool) :
    findBuiltin (if b then "Math.max" else "Math.min") =
      some { name := if b then "Math.max" else "Math.min", call := fun _ => Builtins.Math.extremum b } := by
  cases b <;> rfl

/-- `Math.max` and `Math.min`. -/
theorem builtinOK_extremum (b : Bool) :
    BuiltinOK (if b then "Math.max" else "Math.min") (.fn [] .unknown [] (some .number) .number) := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ hargs _
  simp only [Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [List.map_nil, Ty.subst_nil, Option.map_some] at hargs ⊢
  have hnum := hargs.all_number
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .number (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk (findBuiltin_extremum b)]
    obtain ⟨nums, hnums⟩ := run_forIn_numbers (call := callFunction k) (s := s) (acc := []) hnum
    simp only [Builtins.Math.extremum, run_bind]
    rw [hnums]
    dsimp only
    refine forIn_then (Q := fun r => CallOutcome W s .number r ∧ KeepsClosures s r)
      (fun acc : Option Value × Number => acc.1 = none ∨ acc.1 = some (.number .nan))
      (fun x acc _ => ?_) (.inl rfl) (fun r hp => ?_)
    · by_cases hn : x.isNaN = true
      · exact ⟨_, by simp only [hn, ↓reduceIte, run_pure]; rfl, .inr rfl⟩
      · simp only [hn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, run_ite_yield _ _ _ _ _, .inl rfl⟩
    · rcases hp with hp | hp <;> simp only [hp] <;> exact CallOutcome.number hs

/-- The numeric overload of `Number` does not coerce an object or execute user code. -/
theorem builtinOK_Number : BuiltinOK "Number" numberFn := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ hargs _
  simp only [numberFn, Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [List.map_cons, List.map_nil, Ty.subst_nil, Option.map_none] at hargs ⊢
  obtain ⟨n, vs, rfl⟩ := hargs.first_number
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .number (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s)
    rw [run_callFunction_builtin ho hk (show findBuiltin "Number" = some
      { name := "Number", call := fun _ => Builtins.Number.numberCall,
        construct := some (fun _ call args _ => do
          let _ ← Builtins.Number.numberCall call .undefined args
          unsupported "Number wrapper objects") } from rfl)]
    simp only [Builtins.Number.numberCall, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      run_bind, toNumber, arg, List.getD_cons_zero, run_pure]
    exact CallOutcome.number hs

/-- `Boolean` tests truthiness without coercion or user code. -/
theorem builtinOK_Boolean : BuiltinOK "Boolean" (.fn ["T"] .unknown [.var "T"] none .boolean) := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ _ _
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Ty.fn.inj hF
  simp only [Ty.subst]
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .boolean (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk (show findBuiltin "Boolean" = some
      { name := "Boolean", call := fun _ _ _ args => pure (.bool (toBoolean (arg args 0))),
        construct := some (fun _ _ _ _ => unsupported "Boolean wrapper objects") } from rfl)]
    exact CallOutcome.unchanged hs ⟨_, rfl⟩ trivial

set_option maxRecDepth 100000 in
theorem findBuiltin_random :
    findBuiltin "Math.random" = some { name := "Math.random", call := fun _ _ _ _ => Builtins.Math.random } := rfl

theorem run_random (s : State) :
    run Builtins.Math.random s = (.ok (.number (s.host.randomOracle s.host.randomCursor).value),
      { s with host := { s.host with randomCursor := s.host.randomCursor + 1 } }) := by
  simp only [Logic.run, Builtins.Math.random]
  rfl

/-- `Math.random` changes only the host's random cursor. -/
theorem builtinOK_random : BuiltinOK "Math.random" (.fn [] .unknown [] none .number) := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ _ _
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Ty.fn.inj hF
  simp only [Ty.subst]
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .number (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk findBuiltin_random, run_random]
    let s' : State := { s with host := { s.host with randomCursor := s.host.randomCursor + 1 } }
    have hg : Grows s s' := ⟨fun _ => rfl, fun _ _ h => h, Nat.le_refl _, rfl, rfl, rfl⟩
    have hc : Logic.CellsWF s' := ⟨fun l o h => Logic.ObjWF.mono (s := s) (s' := s') (Nat.le_refl _) (Nat.le_refl _) (hs.cells.objs l o h),
      fun e r h => Logic.EnvWF.mono (s := s) (s' := s') (Nat.le_refl _) (hs.cells.envs e r h)⟩
    have hst : Step W s W s' s.globalEnv {} [] := hg.step hs hc (fun _ o _ h hk => ⟨o, h, hk⟩) _ _ _
    exact ⟨⟨W, hst.ext, ⟨hst.newObjs, hst.newEnvs⟩, hst.ok, hst.preserves,
      fun _ _ _ _ e e' _ _ _ h h' => by rw [show s'.env? _ = s.env? _ from rfl, h] at h'; cases h'; rfl,
      ⟨_, rfl⟩, trivial⟩, fun _ o _ h hk => ⟨o, h, hk⟩⟩

theorem builtinOK_sqrt : BuiltinOK "Math.sqrt" numberFn := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ hargs _
  simp only [numberFn, Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  have := typed_fn_nil hσ
  subst this
  simp only [List.map_cons, List.map_nil, Ty.subst_nil, Option.map_none] at hargs ⊢
  obtain ⟨n, vs, rfl⟩ := hargs.first_number
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s .number (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV (.number n :: vs)) s)
    rw [run_callFunction_builtin ho hk (show findBuiltin "Math.sqrt" =
      some { name := "Math.sqrt", call := fun _ => Builtins.Math.sqrt } from rfl)]
    simp only [Builtins.Math.sqrt, run_bind, toNumber, arg, List.getD_cons_zero, run_pure]
    exact CallOutcome.number hs

theorem globalFnTy_contract {name : String} {F : Ty} (h : globalFnTy name = some F) :
    (∃ a r ps rest res, F = .fn a r ps rest res) ∧ BuiltinOK name F := by
  unfold globalFnTy at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h; exact ⟨⟨_, _, _, _, _, rfl⟩, builtinOK_Boolean⟩

/-- The intrinsic objects satisfy their call signatures. -/
theorem intrinsicCall_contract {name : String} {F : Ty} (h : intrinsicTy name = .intrinsic name (some F)) :
    BuiltinOK name F := by
  simp only [intrinsicTy, Ty.intrinsic.injEq, true_and] at h
  split at h
  · rename_i hn; subst hn; cases h; exact builtinOK_Number
  · cases h

/-- A predicate on its first argument that changes nothing satisfies `(x: unknown) => boolean`. -/
theorem builtinOK_predicate {name : String} {f : CallFn → Value → List Value → M Value}
    (hb : findBuiltin name = some { name := name, call := fun _ => f })
    (hrun : ∀ (s : State) (call : CallFn) (thisV : Value) (args : List Value), (∀ a ∈ args, a.Valid s) →
      ∃ b, run (f call thisV args) s = (.ok (.bool b), s)) :
    BuiltinOK name predicateFn := by
  intro tps recv ps rest res σ hF hσ W s k l o thisV args hs _ ho hk _ _ _ hav
  simp only [predicateFn, Ty.fn.injEq] at hF
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hF
  cases k with
  | zero => exact ⟨trivial, KeepsClosures.self⟩
  | succ k =>
    show CallOutcome W s (Ty.boolean.subst σ) (run (callFunction (k + 1) (.object l) thisV args) s) ∧
      KeepsClosures s (run (callFunction (k + 1) (.object l) thisV args) s)
    rw [run_callFunction_builtin ho hk hb]
    obtain ⟨b, hv⟩ := hrun s (callFunction k) thisV args hav
    rw [hv, Ty.subst_boolean]
    exact CallOutcome.unchanged hs ⟨b, rfl⟩ trivial

set_option maxRecDepth 100000 in
theorem findBuiltin_numberPredicate {m : String} (h : m ∈ ["isInteger", "isSafeInteger", "isFinite", "isNaN"]) :
    findBuiltin ("Number." ++ m) =
      some { name := "Number." ++ m, call := fun _ => Builtins.Number.predicate m } := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- `Number.isInteger`, `isSafeInteger`, `isFinite` and `isNaN` test their argument without
coercion. -/
theorem builtinOK_numberPredicate {m : String} (h : m ∈ ["isInteger", "isSafeInteger", "isFinite", "isNaN"]) :
    BuiltinOK ("Number." ++ m) predicateFn := by
  refine builtinOK_predicate (findBuiltin_numberPredicate h) fun s call thisV args _ => ?_
  simp only [Builtins.Number.predicate]
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

set_option maxRecDepth 100000 in
theorem findBuiltin_isArray :
    findBuiltin "Array.isArray" = some { name := "Array.isArray", call := fun _ => Builtins.Array.isArray } := rfl

/-- Whether a value is an array object, as `Array.isArray` tests in a state. -/
def arrayTest (s : State) : Value → Bool
  | .object l => match s.obj? l with
    | some o => match o.kind with
      | .array .. => true
      | _ => false
    | none => false
  | _ => false

/-- `Array.isArray` reads the kind of an existing object. -/
theorem run_isArray {s : State} {call : CallFn} {thisV : Value} {args : List Value}
    (hav : ∀ a ∈ args, a.Valid s) :
    run (Builtins.Array.isArray call thisV args) s = (.ok (.bool (arrayTest s (arg args 0))), s) := by
  have hv : (arg args 0).Valid s := by
    cases args with
    | nil => trivial
    | cons a _ => exact hav a (by simp)
  simp only [Builtins.Array.isArray, Builtins.Array.isArrayValue]
  generalize arg args 0 = v at hv ⊢
  cases v with
  | object l =>
    have ho : s.obj? l = some s.objs[l] := Array.getElem?_eq_getElem hv
    simp [getObj, run_bind, ho, run_pure, arrayTest]
    cases s.objs[l].kind <;> rfl
  | _ => rfl

theorem builtinOK_isArray : BuiltinOK "Array.isArray" predicateFn :=
  builtinOK_predicate findBuiltin_isArray fun _ _ _ _ hav => ⟨_, run_isArray hav⟩

end JS.Types
