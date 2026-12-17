import JS.Logic

/-!
# Expressions without effects

`evalP s env e`: the value of an expression that reads the state without changing it, extending
`evalPure` with unary operators, the numeric operators on Numbers and `undefined` (which converts
to NaN), loose equality of Numbers, and the calls `Math.floor`, `Math.round`, `Math.sqrt` of one
argument and `Math.max` and `Math.min` of two, when `Math` holds an object whose property is the built-in.
`evalP_converges`: such an expression evaluates to that value, in the same state, with every
fuel above some bound.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- ToNumber of a primitive that converts without running code or reading a string. -/
def toNumberP : Value → Option Number
  | .number n => some n
  | .undefined => some .nan
  | .null => some .posZero
  | .bool b => some (if b then .ofNat 1 else .posZero)
  | _ => none

/-- A binary operator on primitive operands that converts them with `toNumberP`. -/
def binaryQ : BinaryOp → Value → Value → Option Value
  | .strictEq, x, y => some (.bool (isStrictlyEqual x y))
  | .strictNe, x, y => some (.bool !(isStrictlyEqual x y))
  | .looseEq, .number a, .number b => some (.bool (Number.equal a b))
  | .looseNe, .number a, .number b => some (.bool !(Number.equal a b))
  | .looseEq, .undefined, .number _ => some (.bool false)
  | .looseNe, .undefined, .number _ => some (.bool true)
  | .lt, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .bool (Number.lessThan a b == some true)
  | .gt, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .bool (Number.lessThan b a == some true)
  | .le, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .bool (Number.lessThan b a == some false)
  | .ge, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .bool (Number.lessThan a b == some false)
  | .add, .string a, .string b => some (.string (a ++ b))
  | .add, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.add a b)
  | .sub, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.sub a b)
  | .mul, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.mul a b)
  | .div, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.div a b)
  | .shr, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.unsignedRightShift a b)
  | .sar, x, y => (toNumberP x).bind fun a => (toNumberP y).map fun b => .number (Number.signedRightShift a b)
  | _, _, _ => none

/-- A unary operator on a primitive operand. -/
def unaryQ : UnaryOp → Value → Option Value
  | .neg, x => (toNumberP x).map fun a => .number a.neg
  | .plus, x => (toNumberP x).map .number
  | .not, x => some (.bool !(toBoolean x))
  | _, _ => none

/-- `Math.max(a, b)` on Numbers, as the built-in computes it. -/
def maxP (a b : Number) : Number :=
  if a.isNaN then .nan else
  let r := if Number.lessThan .negInf a == some true then a
    else if a.isZero && Number.negInf.isZero && !a.isNegative then a else .negInf
  if b.isNaN then .nan else
  if Number.lessThan r b == some true then b
  else if b.isZero && r.isZero && !b.isNegative then b else r

/-- `Math.min(a, b)` on Numbers, as the built-in computes it. -/
def minP (a b : Number) : Number :=
  if a.isNaN then .nan else
  let r := if Number.lessThan a .posInf == some true then a
    else if a.isZero && Number.posInf.isZero && a.isNegative then a else .posInf
  if b.isNaN then .nan else
  if Number.lessThan b r == some true then b
  else if b.isZero && r.isZero && b.isNegative then b else r

/-- The certified `Math` methods on Number arguments. -/
def mathP : String → List Value → Option Value
  | "floor", [.number x] => some (.number x.floor)
  | "round", [.number x] => some (.number x.round)
  | "sqrt", [.number x] => some (.number (Number.sqrt x))
  | "max", [.number a, .number b] => some (.number (maxP a b))
  | "min", [.number a, .number b] => some (.number (minP a b))
  | _, _ => none

/-- The built-in a `Math` method name denotes. -/
def mathBuiltin (s : State) (env : EnvLoc) (m : String) : Option (Loc × Loc) :=
  match lookupVar s env "Math" with
  | some (.object mo) =>
    match getPropP s mo (ofString m) with
    | some (.object f) =>
      match s.obj? f with
      | some fo =>
        match fo.kind with
        | .builtin n => if n = "Math." ++ m then some (mo, f) else none
        | _ => none
      | none => none
    | _ => none
  | _ => none

/-- The value of an expression without effects. -/
def evalP (s : State) (env : EnvLoc) : Expr → Option Value
  | .num n => some (.number n)
  | .str x => some (.string x)
  | .bool b => some (.bool b)
  | .null => some .null
  | .undefined => some .undefined
  | .ident x => lookupVar s env x
  | .this => thisValueP s env
  | .member obj name => (evalP s env obj).bind fun b => getMemberP s b (.string (ofString name))
  | .index obj key =>
    (evalP s env obj).bind fun b => (evalP s env key).bind fun k => getMemberP s b k
  | .unary op a => (evalP s env a).bind (unaryQ op)
  | .binary op l r =>
    if op = .instanceof ∨ op = .in then none else
    (evalP s env l).bind fun x => (evalP s env r).bind fun y => binaryQ op x y
  | .logical op l r =>
    (evalP s env l).bind fun x =>
      match op with
      | .and => if toBoolean x then evalP s env r else some x
      | .or => if toBoolean x then some x else evalP s env r
      | .nullish => if x matches .undefined | .null then evalP s env r else some x
  | .cond t c a =>
    (evalP s env t).bind fun v => if toBoolean v then evalP s env c else evalP s env a
  | .call c args =>
    match c, args with
    | .member (.ident "Math") m, [.expr a] =>
      (mathBuiltin s env m).bind fun _ => (evalP s env a).bind fun x => mathP m [x]
    | .member (.ident "Math") m, [.expr a, .expr b] =>
      (mathBuiltin s env m).bind fun _ =>
        (evalP s env a).bind fun x => (evalP s env b).bind fun y => mathP m [x, y]
    | _, _ => none
  | _ => none

/-! ## Running the operators -/

section run

variable {s : State} {call : CallFn}

theorem run_toNumber_P {v : Value} {n : Number} (h : toNumberP v = some n) :
    run (toNumber call v) s = (.ok n, s) := by
  cases v <;> simp_all [toNumberP, toNumber]

theorem run_toPrimitive_P {v : Value} {n : Number} {hint : Hint} (h : toNumberP v = some n) :
    run (toPrimitive call v hint) s = (.ok v, s) := by
  cases v <;> simp_all [toNumberP, toPrimitive]

theorem toNumberP_ne_string {v : Value} {n : Number} (h : toNumberP v = some n) :
    ∀ t, v ≠ .string t := by
  intro t e; subst e; simp [toNumberP] at h

theorem run_numeric {x y : Value} {a b : Number} (ha : toNumberP x = some a) (hb : toNumberP y = some b)
    (op : BinaryOp) (f : Number → Number → Number) (hop : numberOp op = some f)
    (hn : op ≠ .add ∧ op ≠ .exp ∧ op ≠ .lt ∧ op ≠ .gt ∧ op ≠ .le ∧ op ≠ .ge ∧ op ≠ .strictEq ∧
      op ≠ .strictNe ∧ op ≠ .looseEq ∧ op ≠ .looseNe ∧ op ≠ .instanceof ∧ op ≠ .in) :
    run (binaryOp call op x y) s = (.ok (.number (f a b)), s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hn
  cases op <;> simp_all [binaryOp, numberOp, run_bind, run_map, run_toNumber_P ha, run_toNumber_P hb]

theorem run_compare {x y : Value} {a b : Number} (ha : toNumberP x = some a) (hb : toNumberP y = some b)
    (op : BinaryOp) (hop : op = .lt ∨ op = .gt ∨ op = .le ∨ op = .ge) :
    run (binaryOp call op x y) s = (.ok (.bool (match op with
      | .lt => Number.lessThan a b == some true
      | .gt => Number.lessThan b a == some true
      | .le => Number.lessThan b a == some false
      | _ => Number.lessThan a b == some false)), s) := by
  have hx := toNumberP_ne_string ha
  have hy := toNumberP_ne_string hb
  rcases hop with rfl | rfl | rfl | rfl <;>
  · simp only [binaryOp, run_bind, run_toPrimitive_P (hint := .number) ha,
      run_toPrimitive_P (hint := .number) hb]
    cases x <;> cases y <;> simp_all [toNumberP, isLessThan, toNumber]

theorem run_add {x y : Value} {a b : Number} (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    run (binaryOp call .add x y) s = (.ok (.number (Number.add a b)), s) := by
  have hx := toNumberP_ne_string ha
  have hy := toNumberP_ne_string hb
  simp only [binaryOp, run_bind, run_toPrimitive_P (hint := .default) ha,
    run_toPrimitive_P (hint := .default) hb]
  cases x <;> cases y <;> simp_all [toNumberP, toNumber]

theorem run_binaryQ {op : BinaryOp} {x y v : Value} (h : binaryQ op x y = some v) :
    run (binaryOp call op x y) s = (.ok v, s) := by
  cases op
  case strictEq => simp only [binaryQ, Option.some.injEq] at h; subst h; simp [binaryOp]
  case strictNe => simp only [binaryQ, Option.some.injEq] at h; subst h; simp [binaryOp]
  case looseEq =>
    cases x <;> cases y <;> simp only [binaryQ, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp [binaryOp, isLooselyEqual, looselyEqualPrimitives, isStrictlyEqual]
  case looseNe =>
    cases x <;> cases y <;> simp only [binaryQ, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp [binaryOp, isLooselyEqual, looselyEqualPrimitives, isStrictlyEqual]
  case lt | gt | le | ge =>
    simp only [binaryQ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    rw [run_compare ha hb _ (by simp)]
  case add =>
    cases x <;> cases y <;> first
      | (simp only [binaryQ, Option.some.injEq] at h; subst h; exact JS.Logic.run_binaryOp (by simp [binaryP]))
      | (simp only [binaryQ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
         obtain ⟨a, ha, b, hb, rfl⟩ := h
         exact run_add ha hb)
  case sub | mul | div | sar | shr =>
    simp only [binaryQ, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact run_numeric ha hb _ _ rfl (by simp)
  all_goals simp [binaryQ] at h

theorem run_unaryQ {op : UnaryOp} {x v : Value} (h : unaryQ op x = some v) :
    run (unaryOp call op x) s = (.ok v, s) := by
  cases op
  case neg =>
    simp only [unaryQ, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [unaryOp, run_map, run_toNumber_P ha]
  case plus =>
    simp only [unaryQ, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [unaryOp, run_map, run_toNumber_P ha]
  case «not» => simp only [unaryQ, Option.some.injEq] at h; subst h; simp [unaryOp]
  all_goals simp [unaryQ] at h

end run

/-! ## The `Math` built-ins -/

section math

variable {s : State} {call : CallFn} {thisV : Value}

set_option maxRecDepth 100000 in
theorem findBuiltin_round :
    findBuiltin "Math.round" =
      some { name := "Math.round", call := fun _ => Builtins.Math.exactUnary "round" } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_sqrt :
    findBuiltin "Math.sqrt" = some { name := "Math.sqrt", call := fun _ => Builtins.Math.sqrt } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_max :
    findBuiltin "Math.max" = some { name := "Math.max", call := fun _ => Builtins.Math.extremum true } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_min :
    findBuiltin "Math.min" = some { name := "Math.min", call := fun _ => Builtins.Math.extremum false } := rfl

theorem run_round {x : Number} {rest : List Value} :
    run (Builtins.Math.exactUnary "round" call thisV (.number x :: rest)) s =
      (.ok (.number x.round), s) := by
  simp [Builtins.Math.exactUnary, toNumber, arg]

theorem run_sqrt {x : Number} {rest : List Value} :
    run (Builtins.Math.sqrt call thisV (.number x :: rest)) s = (.ok (.number (Number.sqrt x)), s) := by
  simp [Builtins.Math.sqrt, toNumber, arg]

/-- A comparison of non-NaN Numbers has a Boolean result. -/
theorem lessThan_some {a b : Number} (ha : a.isNaN = false) (hb : b.isNaN = false) :
    ∃ v, Number.lessThan a b = some v := by
  cases h₁ : a.toRat? <;> cases h₂ : b.toRat? <;>
    simp only [Number.lessThan, ha, hb, Bool.false_or, Bool.false_eq_true, ↓reduceIte, h₁, h₂]
  all_goals first | exact ⟨_, rfl⟩ | (split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩))

theorem run_max {a b : Number} :
    run (Builtins.Math.extremum true call thisV [.number a, .number b]) s =
      (.ok (.number (maxP a b)), s) := by
  have hz : Number.negInf.isZero = false := by decide
  have hn : Number.negInf.isNaN = false := by decide
  simp only [Builtins.Math.extremum, maxP]
  simp only [toNumber, List.forIn_cons, List.forIn_nil, run_bind, pure_bind]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp [ha, hb, hz, run_bind]
  all_goals try (obtain ⟨c1, h1⟩ := lessThan_some hn ha; cases c1 <;> cases haz : a.isZero <;>
    cases han : a.isNegative <;> simp [h1, haz, hz, run_bind]; done)
  obtain ⟨c1, h1⟩ := lessThan_some hn ha
  obtain ⟨c2, h2⟩ := lessThan_some ha hb
  obtain ⟨c3, h3⟩ := lessThan_some hn hb
  cases c1 <;> cases c2 <;> cases c3 <;> cases hbz : b.isZero <;> cases haz : a.isZero <;>
    cases hbn : b.isNegative <;> cases han : a.isNegative <;>
    simp [h1, h2, h3, haz, hz]

theorem run_min {a b : Number} :
    run (Builtins.Math.extremum false call thisV [.number a, .number b]) s =
      (.ok (.number (minP a b)), s) := by
  have hz : Number.posInf.isZero = false := by decide
  have hn : Number.posInf.isNaN = false := by decide
  simp only [Builtins.Math.extremum, minP]
  simp only [toNumber, List.forIn_cons, List.forIn_nil, run_bind, pure_bind]
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp [ha, hb, hz, run_bind]
  all_goals try (obtain ⟨c1, h1⟩ := lessThan_some ha hn; cases c1 <;> cases haz : a.isZero <;>
    cases han : a.isNegative <;> simp [h1, haz, hz, run_bind]; done)
  obtain ⟨c1, h1⟩ := lessThan_some ha hn
  obtain ⟨c2, h2⟩ := lessThan_some hb ha
  obtain ⟨c3, h3⟩ := lessThan_some hb hn
  cases c1 <;> cases c2 <;> cases c3 <;> cases hbz : b.isZero <;> cases haz : a.isZero <;>
    cases hbn : b.isNegative <;> cases han : a.isNegative <;>
    simp [h1, h2, h3, haz, hz]

end math

/-! ## Convergence -/

section converges

variable {s : State} {env : EnvLoc}

theorem Total.converges_ok {α : Type} {c : Nat → M α} {a : α}
    (h : Total c ⟨fun a' s' => a' = a ∧ s' = s, fun _ _ => False⟩ s) : Converges c s (.ok a, s) := by
  obtain ⟨⟨r, s'⟩, hc, hq⟩ := h
  rcases r with e | a'
  · cases e <;> cases hq
  · obtain ⟨rfl, rfl⟩ := hq; exact hc

theorem mathBuiltin_spec {m : String} {mo f : Loc} (h : mathBuiltin s env m = some (mo, f)) :
    lookupVar s env "Math" = some (.object mo) ∧ getPropP s mo (ofString m) = some (.object f) ∧
      ∃ fo, s.obj? f = some fo ∧ fo.kind = .builtin ("Math." ++ m) := by
  unfold mathBuiltin at h
  split at h <;> try cases h
  rename_i mo' hm
  split at h <;> try cases h
  rename_i f' hf
  split at h <;> try cases h
  rename_i fo hfo
  split at h <;> try cases h
  rename_i n hk
  split at h <;> try cases h
  rename_i hn
  subst hn
  exact ⟨hm, hf, fo, hfo, hk⟩

theorem converges_math {m : String} {args : List ArrayElem} {vs : List Value} {v : Value} {mo f : Loc}
    (hb : mathBuiltin s env m = some (mo, f)) (hargs : Converges (evalArgs · env args) s (.ok vs, s))
    (hv : mathP m vs = some v) :
    Converges (evalExpr · env (.call (.member (.ident "Math") m) args)) s (.ok v, s) := by
  obtain ⟨hm, hf, fo, hfo, hk⟩ := mathBuiltin_spec hb
  refine Total.converges_ok (evalExpr_call_member (obj := .ident "Math") (by simpa [evalPure] using hm) hf ?_)
  refine Total.of_converges hargs ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩, ?_⟩
  unfold mathP at hv
  split at hv <;> (try cases hv)
  · exact callFunction_builtin hfo hk findBuiltin_floor (Total.of_forall (fun _ => run_floor (thisV := .object mo)) ⟨rfl, rfl⟩)
  · exact callFunction_builtin hfo hk findBuiltin_round (Total.of_forall (fun _ => run_round (thisV := .object mo)) ⟨rfl, rfl⟩)
  · exact callFunction_builtin hfo hk findBuiltin_sqrt (Total.of_forall (fun _ => run_sqrt (thisV := .object mo)) ⟨rfl, rfl⟩)
  · exact callFunction_builtin hfo hk findBuiltin_max (Total.of_forall (fun _ => run_max (thisV := .object mo)) ⟨rfl, rfl⟩)
  · exact callFunction_builtin hfo hk findBuiltin_min (Total.of_forall (fun _ => run_min (thisV := .object mo)) ⟨rfl, rfl⟩)

theorem converges_args₁ {a : Expr} {x : Value} (ha : Converges (evalExpr · env a) s (.ok x, s)) :
    Converges (evalArgs · env [.expr a]) s (.ok [x], s) :=
  Total.converges_ok (evalArgs_total (evalElems_expr (Total.of_converges ha (evalElems_nil ⟨rfl, rfl⟩))))

theorem converges_args₂ {a b : Expr} {x y : Value} (ha : Converges (evalExpr · env a) s (.ok x, s))
    (hb : Converges (evalExpr · env b) s (.ok y, s)) :
    Converges (evalArgs · env [.expr a, .expr b]) s (.ok [x, y], s) :=
  Total.converges_ok (evalArgs_total (evalElems_expr (Total.of_converges ha
    (evalElems_expr (Total.of_converges hb (evalElems_nil ⟨rfl, rfl⟩))))))

theorem evalP_converges :
    (e : Expr) → {v : Value} → evalP s env e = some v → Converges (evalExpr · env e) s (.ok v, s)
  | .num n, v, h => by
    simp only [evalP, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.num n)) fun _ => rfl).of_succ
  | .str x, v, h => by
    simp only [evalP, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.str x)) fun _ => rfl).of_succ
  | .bool b, v, h => by
    simp only [evalP, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.bool b)) fun _ => rfl).of_succ
  | .null, v, h => by
    simp only [evalP, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env .null) fun _ => rfl).of_succ
  | .undefined, v, h => by
    simp only [evalP, Option.some.injEq] at h; subst h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env .undefined) fun _ => rfl).of_succ
  | .ident x, v, h => by
    simp only [evalP] at h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env (.ident x)) fun _ => by
      simp only [evalExpr]; exact run_getBinding_of_lookupVar h).of_succ
  | .member obj name, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hv⟩ := h
    exact Converges.of_succ ((evalP_converges obj hb).bind_ok
      (d := fun k b => getMember (callFunction k) b (.string (ofString name)))
      (Converges.of_forall fun _ => run_getMember hv) |>.of_eq fun _ => rfl)
  | .index obj key, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, kv, hk, hv⟩ := h
    exact Converges.of_succ ((evalP_converges obj hb).bind_ok
      (d := fun k b => evalExpr k env key >>= fun kv => getMember (callFunction k) b kv)
      ((evalP_converges key hk).bind_ok (d := fun k kv => getMember (callFunction k) b kv)
      (Converges.of_forall fun _ => run_getMember hv)) |>.of_eq fun _ => rfl)
  | .unary op a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hv⟩ := h
    exact Converges.of_succ ((evalP_converges a hx).bind_ok
      (d := fun k x => unaryOp (callFunction k) op x)
      (Converges.of_forall fun _ => run_unaryQ hv) |>.of_eq fun _ => rfl)
  | .binary op l r, v, h => by
    simp only [evalP] at h
    split at h
    · cases h
    · rename_i hop
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨x, hx, y, hy, hv⟩ := h
      exact Converges.of_succ ((evalP_converges l hx).bind_ok
        (d := fun k x => evalExpr k env r >>= fun y => binaryOp (callFunction k) op x y)
        ((evalP_converges r hy).bind_ok (d := fun k y => binaryOp (callFunction k) op x y)
        (Converges.of_forall fun _ => run_binaryQ hv)) |>.of_eq fun _ => by
          cases op <;> first | rfl | (exfalso; exact hop (by simp)))
  | .logical op l r, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hv⟩ := h
    refine Converges.of_succ (Converges.of_eq ((evalP_converges l hx).bind_ok
      (d := fun k x => match op with
        | .and => if toBoolean x then evalExpr k env r else pure x
        | .or => if toBoolean x then pure x else evalExpr k env r
        | .nullish => if x matches .undefined | .null then evalExpr k env r else pure x) ?_)
      (fun _ => rfl))
    cases op <;> simp only at hv ⊢
    · split at hv
      · simp only [*, ↓reduceIte]; exact evalP_converges r hv
      · simp only [*, Bool.false_eq_true, ↓reduceIte]; cases hv
        exact Converges.of_forall fun _ => rfl
    · split at hv
      · simp only [*, ↓reduceIte]; cases hv; exact Converges.of_forall fun _ => rfl
      · simp only [*, Bool.false_eq_true, ↓reduceIte]; exact evalP_converges r hv
    · cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
        first | exact evalP_converges r hv | (cases hv; exact Converges.of_forall fun _ => rfl)
  | .cond t c a, v, h => by
    simp only [evalP, Option.bind_eq_some_iff] at h
    obtain ⟨b, hb, hv⟩ := h
    refine Converges.of_succ (Converges.of_eq ((evalP_converges t hb).bind_ok
      (d := fun k b => if toBoolean b then evalExpr k env c else evalExpr k env a) ?_)
      (fun _ => rfl))
    split at hv
    · simp only [*, ↓reduceIte]; exact evalP_converges c hv
    · simp only [*, Bool.false_eq_true, ↓reduceIte]; exact evalP_converges a hv
  | .call c args, v, h => by
    unfold evalP at h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨mo, f⟩, hb, x, hx, hv⟩ := h
      exact converges_math hb (converges_args₁ (evalP_converges _ hx)) hv
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨mo, f⟩, hb, x, hx, y, hy, hv⟩ := h
      exact converges_math hb (converges_args₂ (evalP_converges _ hx) (evalP_converges _ hy)) hv
    · cases h
  | .this, v, h => by
    simp only [evalP] at h
    exact (Converges.of_forall (c := fun k => evalExpr (k + 1) env .this) fun _ => by
      simp only [evalExpr]; exact run_resolveThis h).of_succ
  | .template _ _, v, h | .array _, v, h | .object _, v, h | .function _, v, h
  | .class _ _, v, h | .assign _ _ _, v, h | .update _ _ _, v, h
  | .superMember _, v, h | .superIndex _, v, h | .optionalChain _ _, v, h
  | .new _ _, v, h | .superCall _, v, h | .seq _ _, v, h | .yield _, v, h | .yieldStar _, v, h
  | .await _, v, h => by simp [evalP] at h
termination_by e => sizeOf e

end converges

end JS.Shallow
