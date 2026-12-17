import JS.Logic.Iterator

/-!
# Expressions

Total-correctness rules for the evaluation of expressions.

Expressions that read the state without changing it (literals, names, data property reads,
operators on primitives, `&&`, `||`, `??` and `?:`) are evaluated by `evalPure`, a function of
the state; `evalPure_converges` proves once that `evalExpr` agrees with it. The rules for the
other forms take postconditions for their parts: array literals with spread elements over dense
arrays, which iterate with the realm's array iterator, calls through names and data properties,
and `++`/`--` on names.
-/

namespace JS.Logic

open JSString (ofString)

/-! ## Convergence helpers -/

section

variable {α : Type} {s : State} {Q : Post α}

theorem Converges.of_forall {c : Nat → M α} {o} (h : ∀ k, run (c k) s = o) : Converges c s o :=
  ⟨0, fun k _ => h k⟩

theorem Converges.of_eq {c c' : Nat → M α} {o} (h : Converges c s o) (hc : ∀ k, c k = c' k) :
    Converges c' s o := h.congr hc

theorem Total.succ {c : Nat → M α} (h : Total c Q s) : Total (fun k => c (k + 1)) Q s := by
  obtain ⟨o, hc, hq⟩ := h
  exact ⟨o, hc.succ, hq⟩

theorem Total.of_forall {c : Nat → M α} {o} (h : ∀ k, run (c k) s = o) (hq : Q.holds o) :
    Total c Q s := ⟨o, Converges.of_forall h, hq⟩

theorem Total.of_run {c : M α} {o} (h : run c s = o) (hq : Q.holds o) : Total (fun _ => c) Q s :=
  Total.of_forall (fun _ => h) hq

/-- A computation that ends normally with any fuel, followed by more. -/
theorem Total.bind_step {β : Type} {c : Nat → M β} {d : Nat → β → M α} {b : β} {s' : State}
    (hc : ∀ k, run (c k) s = (.ok b, s')) (h : Total (fun k => d k b) Q s') :
    Total (fun k => c k >>= d k) Q s := by
  apply Total.bind
  exact ⟨_, Converges.of_forall hc, h⟩

/-- A computation that converges to a normal result, followed by more. -/
theorem Total.bind_converges {β : Type} {c : Nat → M β} {d : Nat → β → M α} {b : β} {s' : State}
    (hc : Converges c s (.ok b, s')) (h : Total (fun k => d k b) Q s') :
    Total (fun k => c k >>= d k) Q s := by
  apply Total.bind
  exact ⟨_, hc, h⟩

/-- A computation that ends normally without changing the state, followed by more. -/
theorem Total.bind_run {β : Type} {c : Nat → M β} {d : Nat → β → M α} {b : β}
    (hc : ∀ k, run (c k) s = (.ok b, s)) (h : Total (fun k => d k b) Q s) :
    Total (fun k => c k >>= d k) Q s := by
  apply Total.bind
  exact ⟨_, Converges.of_forall hc, h⟩

end

/-! ## Number literals

The frontend encodes a numeric literal by its binary64 bit pattern; these are the small natural
numbers the examples use. -/

theorem number_zero : (⟨0⟩ : Number) = .ofNat 0 := by
  rw [Number.ofNat_eq_ofInt]; exact Number.ofInt_zero.symm

theorem number_one : (⟨0x3ff0000000000000⟩ : Number) = .ofNat 1 := by
  set_option exponentiation.threshold 2048 in decide

theorem number_two : (⟨0x4000000000000000⟩ : Number) = .ofNat 2 := by
  set_option exponentiation.threshold 2048 in decide

/-! ## Primitive operators -/

/-- A binary operator on primitive operands, which runs no code. -/
def binaryP : BinaryOp → Value → Value → Option Value
  | .strictEq, x, y => some (.bool (isStrictlyEqual x y))
  | .strictNe, x, y => some (.bool !(isStrictlyEqual x y))
  | .lt, .number a, .number b => some (.bool (Number.lessThan a b == some true))
  | .gt, .number a, .number b => some (.bool (Number.lessThan b a == some true))
  | .le, .number a, .number b => some (.bool (Number.lessThan b a == some false))
  | .ge, .number a, .number b => some (.bool (Number.lessThan a b == some false))
  | .add, .string a, .string b => some (.string (a ++ b))
  | .add, .number a, .number b => some (.number (Number.add a b))
  | .sub, .number a, .number b => some (.number (Number.sub a b))
  | .mul, .number a, .number b => some (.number (Number.mul a b))
  | .div, .number a, .number b => some (.number (Number.div a b))
  | _, _, _ => none

theorem run_binaryOp {s : State} {call : CallFn} {op : BinaryOp} {x y v : Value}
    (h : binaryP op x y = some v) : run (binaryOp call op x y) s = (.ok v, s) := by
  unfold binaryP at h
  split at h <;> cases h <;>
    simp [binaryOp, toPrimitive, isLessThan, toNumber, numberOp, primitiveToString]

/-! ## Expressions without effects -/

/-- The value of an expression that reads the state without changing it, or `none` when the
expression is of another form or its evaluation would run code, throw or abort. -/
def evalPure (s : State) (env : EnvLoc) : Expr → Option Value
  | .num n => some (.number n)
  | .str x => some (.string x)
  | .bool b => some (.bool b)
  | .null => some .null
  | .undefined => some .undefined
  | .ident x => lookupVar s env x
  | .member obj name => (evalPure s env obj).bind fun b => getMemberP s b (.string (ofString name))
  | .index obj key =>
    (evalPure s env obj).bind fun b => (evalPure s env key).bind fun k => getMemberP s b k
  | .binary op l r =>
    if op = .instanceof ∨ op = .in then none else
    (evalPure s env l).bind fun x => (evalPure s env r).bind fun y => binaryP op x y
  | .logical op l r =>
    (evalPure s env l).bind fun x =>
      match op with
      | .and => if toBoolean x then evalPure s env r else some x
      | .or => if toBoolean x then some x else evalPure s env r
      | .nullish => if x matches .undefined | .null then evalPure s env r else some x
  | .cond t c a =>
    (evalPure s env t).bind fun v => if toBoolean v then evalPure s env c else evalPure s env a
  | _ => none

theorem evalPure_converges {s : State} {env : EnvLoc} :
    (e : Expr) → {v : Value} → evalPure s env e = some v →
      Converges (evalExpr · env e) s (.ok v, s)
  | .num n, v, h => by
    simp only [evalPure, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.num n)) fun _ => rfl).of_succ
  | .str x, v, h => by
    simp only [evalPure, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.str x)) fun _ => rfl).of_succ
  | .bool b, v, h => by
    simp only [evalPure, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.bool b)) fun _ => rfl).of_succ
  | .null, v, h => by
    simp only [evalPure, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env .null) fun _ => rfl).of_succ
  | .undefined, v, h => by
    simp only [evalPure, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env .undefined) fun _ => rfl).of_succ
  | .ident x, v, h => by
    simp only [evalPure] at h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.ident x)) fun _ => by
      simp only [evalExpr]; exact run_getBinding_of_lookupVar h).of_succ
  | .member obj name, v, h => by
    simp only [evalPure, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hv⟩ := h
    exact Converges.of_succ ((evalPure_converges obj hb).bind_ok
      (d := fun k b => getMember (callFunction k) b (.string (ofString name)))
      (Converges.of_forall fun _ => run_getMember hv) |>.of_eq fun _ => rfl)
  | .index obj key, v, h => by
    simp only [evalPure, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, kv, hk, hv⟩ := h
    exact Converges.of_succ ((evalPure_converges obj hb).bind_ok
      (d := fun k b => evalExpr k env key >>= fun kv => getMember (callFunction k) b kv)
      ((evalPure_converges key hk).bind_ok (d := fun k kv => getMember (callFunction k) b kv)
      (Converges.of_forall fun _ => run_getMember hv)) |>.of_eq fun _ => rfl)
  | .binary op l r, v, h => by
    simp only [evalPure] at h
    split at h
    · cases h
    · rename_i hop
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      exact Converges.of_succ ((evalPure_converges l hx).bind_ok
        (d := fun k x => evalExpr k env r >>= fun y => binaryOp (callFunction k) op x y)
        ((evalPure_converges r hy).bind_ok (d := fun k y => binaryOp (callFunction k) op x y)
        (Converges.of_forall fun _ => run_binaryOp hv)) |>.of_eq fun _ => by
          cases op <;> first | rfl | (exfalso; exact hop (by simp)))
  | .logical op l r, v, h => by
    simp only [evalPure, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hv⟩ := h
    refine Converges.of_succ (Converges.of_eq ((evalPure_converges l hx).bind_ok
      (d := fun k x => match op with
        | .and => if toBoolean x then evalExpr k env r else pure x
        | .or => if toBoolean x then pure x else evalExpr k env r
        | .nullish => if x matches .undefined | .null then evalExpr k env r else pure x) ?_)
      (fun _ => rfl))
    cases op <;> simp only at hv ⊢
    · split at hv
      · simp only [*, ↓reduceIte]; exact evalPure_converges r hv
      · simp only [*, Bool.false_eq_true, ↓reduceIte]; cases hv
        exact Converges.of_forall fun _ => rfl
    · split at hv
      · simp only [*, ↓reduceIte]; cases hv; exact Converges.of_forall fun _ => rfl
      · simp only [*, Bool.false_eq_true, ↓reduceIte]; exact evalPure_converges r hv
    · cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
        first | exact evalPure_converges r hv | (cases hv; exact Converges.of_forall fun _ => rfl)
  | .cond t c a, v, h => by
    simp only [evalPure, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hv⟩ := h
    refine Converges.of_succ (Converges.of_eq ((evalPure_converges t hb).bind_ok
      (d := fun k b => if toBoolean b then evalExpr k env c else evalExpr k env a) ?_)
      (fun _ => rfl))
    split at hv
    · simp only [*, ↓reduceIte]; exact evalPure_converges c hv
    · simp only [*, Bool.false_eq_true, ↓reduceIte]; exact evalPure_converges a hv
  | .template _ _, v, h | .this, v, h | .array _, v, h | .object _, v, h | .function _, v, h
  | .class _ _, v, h | .unary _ _, v, h | .assign _ _ _, v, h | .update _ _ _, v, h
  | .superMember _, v, h | .superIndex _, v, h | .optionalChain _ _, v, h | .call _ _, v, h
  | .new _ _, v, h | .superCall _, v, h | .seq _ _, v, h => by simp [evalPure] at h
termination_by e => sizeOf e

/-- An expression without effects: its value, in the same state. -/
theorem Total.evalPure {s : State} {env : EnvLoc} {e : Expr} {v : Value} {Q : Post Value}
    (h : evalPure s env e = some v) (hq : Q.ok v s) : Total (evalExpr · env e) Q s :=
  ⟨_, evalPure_converges e h, hq⟩


/-! ## Spread -/

theorem Kept.extends {s s' : State} (h : Kept s s') (he : s'.envs = s.envs) : Extends s s' :=
  ⟨h.objs_size, by rw [he]; exact Nat.le_refl _, h.obj, fun e _ => by simp [State.env?, he], h.intrinsics,
    h.globalEnv⟩

/-- Iterating a dense array to the end with GetIterator and IteratorToList, as a spread element
does, gives its elements and keeps every cell. -/
theorem converges_spread {s : State} {l : Loc} {vals : List Value} (hw : World s)
    (h : DenseArray s l vals) :
    ∃ s', Converges (fun k => getIterator (callFunction k) (.object l) >>= fun r =>
        iteratorToList k (callFunction k) r) s (.ok vals, s') ∧ World s' ∧ Extends s s' ∧ s'.host = s.host := by
  obtain ⟨r, σ, -, hget, hit, he, hh⟩ := run_getIterator hw (Kept.refl s) hw.cells h
  obtain ⟨s', hlist, hc, hk, he', hh'⟩ := hit.toList
  refine ⟨s', ⟨vals.length + 1, fun k hk' => ?_⟩, hw.of_kept hk hc, hk.extends (he'.trans he), hh'.trans hh⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [run_bind_ok (hget k), hlist (k + 1) k (by omega)]
  simp

/-! ## Array literals -/

/-- The array an array literal with the element values `vals` creates. -/
def literalArray (proto : Loc) (vals : List (Option Value)) : Obj :=
  { kind := .array vals.length true,
    props := vals.zipIdx.filterMap fun (v, i) => v.map fun v => ((JSString.ofNat i : PropertyKey), Property.data v),
    proto := some proto }

theorem literalArray_some (proto : Loc) (vals : List Value) :
    literalArray proto (vals.map some) = denseArray proto vals := by
  simp only [literalArray, denseArray, arrayPrefix, List.length_map, zipIdx_some_denseProps]

section literals

variable {s : State} {env : EnvLoc} {Q : Post (List (Option Value))}

theorem evalElems_nil (hq : Q.ok [] s) : Total (evalElems · env []) Q s :=
  Total.of_succ (Total.of_forall (c := fun k => evalElems (k + 1) env []) (fun _ => rfl) hq)

theorem evalElems_expr {e : Expr} {rest : List ArrayElem}
    (h : Total (evalExpr · env e)
      ⟨fun v => Total (evalElems · env rest) ⟨fun vs => Q.ok (some v :: vs), Q.throw⟩, Q.throw⟩ s) :
    Total (evalElems · env (.expr e :: rest)) Q s := by
  apply Total.of_succ
  refine Total.congr (c := fun k => evalExpr k env e >>= fun v => evalElems k env rest >>= fun vs =>
    pure (some v :: vs)) (fun k => by simp [evalElems]) ?_
  apply Total.bind
  refine Total.mono h (fun v s1 hv => ?_) (fun _ _ h => h)
  apply Total.bind
  exact Total.mono hv (fun vs s2 h => Total.pure h) (fun _ _ h => h)

/-- A spread element over a dense array: its elements, in a later world that keeps every cell. -/
theorem evalElems_spread {e : Expr} {rest : List ArrayElem}
    (h : Total (evalExpr · env e)
      ⟨fun v s1 => ∃ l vals, v = .object l ∧ World s1 ∧ DenseArray s1 l vals ∧
        ∀ s2, World s2 → Extends s1 s2 → s2.host = s1.host →
          Total (evalElems · env rest) ⟨fun vs => Q.ok (vals.map some ++ vs), Q.throw⟩ s2,
       Q.throw⟩ s) :
    Total (evalElems · env (.spread e :: rest)) Q s := by
  apply Total.of_succ
  refine Total.congr (c := fun k => evalExpr k env e >>= fun v =>
    (getIterator (callFunction k) v >>= fun r => iteratorToList k (callFunction k) r) >>= fun vals =>
      evalElems k env rest >>= fun vs => pure (vals.map some ++ vs)) (fun k => by simp [evalElems]) ?_
  apply Total.bind
  refine Total.mono h (fun v s1 hv => ?_) (fun _ _ h => h)
  obtain ⟨l, vals, rfl, hw1, hd, hrest⟩ := hv
  obtain ⟨s2, hc, hw2, hx, hh⟩ := converges_spread hw1 hd
  refine Total.bind_converges hc ?_
  apply Total.bind
  exact Total.mono (hrest s2 hw2 hx hh) (fun vs s3 h => Total.pure h) (fun _ _ h => h)

/-- An array literal of at most 2^32 − 1 elements allocates an array with the elements' values. -/
theorem evalExpr_array {elems : List ArrayElem} {Q : Post Value}
    (h : Total (evalElems · env elems)
      ⟨fun vals s1 => vals.length ≤ 2^32 - 1 ∧ Q.ok (.object s1.objs.size)
        { s1 with objs := s1.objs.push (literalArray s1.intrinsics.arrayPrototype vals) }, Q.throw⟩ s) :
    Total (evalExpr · env (.array elems)) Q s := by
  apply Total.of_succ
  apply Total.bind
  refine Total.mono h (fun vals s1 ⟨hlen, hv⟩ => ?_) (fun _ _ h => h)
  exact Total.of_run (o := (.ok _, _))
    (by simp [run_bind, run_map, intrinsics, run_allocObj, show ¬ vals.length > 4294967295 by omega]; rfl) hv

theorem evalArgs_total {args : List ArrayElem} {Q : Post (List Value)}
    (h : Total (evalElems · env args) ⟨fun vals => Q.ok (vals.map (·.getD .undefined)), Q.throw⟩ s) :
    Total (evalArgs · env args) Q s := by
  apply Total.of_succ
  apply Total.bind
  exact Total.mono h (fun vals s1 hv => Total.pure hv) (fun _ _ h => h)

end literals

/-! ## Calls -/

/-- A function object: a closure or a built-in. -/
def Callable (s : State) (f : Value) : Prop :=
  ∃ l o, f = .object l ∧ s.obj? l = some o ∧ ((∃ c, o.kind = .closure c) ∨ ∃ n, o.kind = .builtin n)

section calls

variable {s : State} {env : EnvLoc} {Q : Post Value}

theorem run_isCallable {f : Value} (h : Callable s f) : run (isCallable f) s = (.ok true, s) := by
  obtain ⟨l, o, rfl, ho, ⟨c, hk⟩ | ⟨n, hk⟩⟩ := h <;> simp [isCallable, run_bind, run_getObj ho, hk]

/-- The postcondition of the arguments of a call: the callee is a function object, and the call
satisfies `Q`. -/
def Post.call (Q : Post Value) (f thisV : Value) : Post (List Value) :=
  ⟨fun argv s1 => Callable s1 f ∧ Total (callFunction · f thisV argv) Q s1, Q.throw⟩

theorem total_call_tail {c : Nat → M (List Value)} {g : Nat → List Value → M Value}
    {f : Value} {Q : Post Value}
    (h : Total c ⟨fun argv s1 => Callable s1 f ∧ Total (fun k => g k argv) Q s1, Q.throw⟩ s) :
    Total (fun k => c k >>= fun argv =>
      (do unless ← isCallable f do throwError .type "Value is not a function"
          g k argv)) Q s := by
  apply Total.bind
  refine Total.mono h (fun argv s1 ⟨hc, ht⟩ => ?_) (fun _ _ h => h)
  refine Total.bind_run (fun _ => run_isCallable hc) ?_
  simpa using ht

/-- `Post.call` for a callee and argument list one fuel step later. -/
theorem Post.call_succ {f thisV : Value} {args : List ArrayElem} {Q : Post Value}
    (h : Total (evalArgs · env args) (Q.call f thisV) s) :
    Total (fun k => evalArgs (k + 1) env args) ⟨fun argv s1 => Callable s1 f ∧
      Total (fun k => callFunction (k + 1) f thisV argv) Q s1, Q.throw⟩ s :=
  Total.mono h.succ (fun _ _ ⟨hc, ht⟩ => ⟨hc, ht.succ⟩) (fun _ _ h => h)

/-- A call of a function bound to a name, or imported by it: its `this` is `undefined`. -/
theorem evalExpr_call_ident {x : String} {args : List ArrayElem} {f : Value}
    (hf : lookupValue s env x = some f) (h : Total (evalArgs · env args) (Q.call f .undefined) s) :
    Total (evalExpr · env (.call (.ident x) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  refine Total.bind_run (fun _ => run_getBinding_of_lookupValue hf) ?_
  exact total_call_tail (Post.call_succ h)

/-- A call of a method found as a data property of an object: its `this` is the object. -/
theorem evalExpr_call_member {obj : Expr} {name : String} {args : List ArrayElem} {l : Loc}
    {f : Value} (hobj : evalPure s env obj = some (.object l))
    (hf : getPropP s l (ofString name) = some f)
    (h : Total (evalArgs · env args) (Q.call f (.object l)) s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine ⟨_, evalPure_converges obj hobj, ?_⟩
  show Total _ Q s
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf hf) ?_
  exact total_call_tail (Post.call_succ h)

end calls

/-! ## Arguments without effects -/

/-- The values of an argument list whose elements are expressions without effects. -/
def evalPureArgs (s : State) (env : EnvLoc) : List ArrayElem → Option (List Value)
  | [] => some []
  | .expr e :: rest => (evalPure s env e).bind fun v => (evalPureArgs s env rest).map (v :: ·)
  | _ :: _ => none

theorem evalElems_pure {s : State} {env : EnvLoc} {Q : Post (List (Option Value))} :
    ∀ {args : List ArrayElem} {vs : List Value}, evalPureArgs s env args = some vs →
      Q.ok (vs.map some) s → Total (evalElems · env args) Q s
  | [], vs, h, hq => by
    simp only [evalPureArgs, Option.some.injEq] at h; subst h; exact evalElems_nil hq
  | .expr e :: rest, vs, h, hq => by
    simp only [evalPureArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    exact evalElems_expr (Total.evalPure hv (evalElems_pure hvs hq))
  | .spread _ :: _, _, h, _ | .hole :: _, _, h, _ => by simp [evalPureArgs] at h

theorem evalArgs_pure {s : State} {env : EnvLoc} {Q : Post (List Value)} {args : List ArrayElem}
    {vs : List Value} (h : evalPureArgs s env args = some vs) (hq : Q.ok vs s) :
    Total (evalArgs · env args) Q s :=
  evalArgs_total (evalElems_pure h (by simpa [Function.comp_def] using hq))

/-! ## Conditional expressions -/

theorem evalExpr_cond {s : State} {env : EnvLoc} {Q : Post Value} {t c a : Expr}
    (h : Total (evalExpr · env t) ⟨fun v s1 => if toBoolean v then Total (evalExpr · env c) Q s1
      else Total (evalExpr · env a) Q s1, Q.throw⟩ s) :
    Total (evalExpr · env (.cond t c a)) Q s := by
  apply Total.of_succ
  apply Total.bind
  refine Total.mono h (fun v s1 hv => ?_) (fun _ _ h => h)
  show Total (fun k => if toBoolean v then evalExpr k env c else evalExpr k env a) Q s1
  by_cases hb : toBoolean v <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> exact hv

/-! ## Updates -/

/-- `x++`, `x--`, `++x` and `--x` on a mutable binding holding a Number. -/
theorem evalExpr_update_ident {s : State} {env : EnvLoc} {Q : Post Value} {x : String}
    {increment pre : Bool} {l : EnvLoc} {b : Binding} {r : EnvRec} {n : Number}
    (hl : lookupBinding s env x = some (l, b)) (hr : s.env? l = some r)
    (hv : b.value = some (.number n)) (hm : b.mutable)
    (hq : let n' := if increment then Number.add n (.ofNat 1) else Number.sub n (.ofNat 1)
      Q.ok (.number (if pre then n' else n)) (writeBinding s l r x { b with value := some (.number n') })) :
    Total (evalExpr · env (.update increment pre (.ident x))) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, putRef, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_getBinding hl hv) ?_
  conv => enter [1, k]; simp only [toNumber, pure_bind]
  refine Total.of_run (o := (.ok _, _)) ?_ hq
  rw [run_bind_ok (run_setBinding hl hr (by simp [hv]) hm)]
  rfl

end JS.Logic
