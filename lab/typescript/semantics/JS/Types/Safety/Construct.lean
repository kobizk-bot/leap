import JS.Types.Safety.CallExpr
import JS.Types.Safety.MathLib

/-!
# Constructing errors

`new E(message)` with an intrinsic error constructor `E` allocates an error whose prototype is the
realm's for `E`, read from `E.prototype`, with the message string, if any. It runs no code of the
program: the message is a string, and there is no options argument.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_pure run_throw)
open _root_.JS.JSString (ofString)

/-- The error object constructed with the prototype `p` and the message, if any. -/
def constructedError (p : Loc) (msg : Option JSString) : Obj :=
  { kind := .error, proto := some p, unmodelled := [ofString "stack"],
    props := match msg with
      | none => []
      | some str => [(.string (ofString "message"), Property.data (Value.string str) true false true)] }

/-- The message argument of an error constructor: a string, or `undefined`. -/
def messageOf : Value → Option JSString
  | .string str => some str
  | _ => none

section create

variable {s : State}

/-- Creating an error with a string or missing message and no options. -/
theorem run_errorCreate {p : Loc} {call : CallFn} {vs : List Value}
    (hm : arg vs 0 = .undefined ∨ ∃ str, arg vs 0 = .string str) (h1 : arg vs 1 = .undefined) :
    run (Builtins.Error.create p call vs) s =
      (.ok (.object s.objs.size), { s with objs := s.objs.push (constructedError p (messageOf (arg vs 0))) }) := by
  simp only [Builtins.Error.create, h1]
  rcases hm with hm | ⟨str, hm⟩
  · simp [hm, Logic.run_map, Logic.run_allocObj, constructedError, messageOf]
  · simp [run_bind, hm, Logic.run_allocObj, constructedError, messageOf, toJSString, primitiveToString,
      defineBuiltinProperty, modifyObj, getObj, setObj, Array.set!_eq_setIfInBounds]
    rw [Logic.run_map, Logic.run_modify]
    simp [Logic.push_setIfInBounds]

set_option maxRecDepth 100000 in
theorem findBuiltin_error {n : String} (h : n ∈ errorNames) :
    findBuiltin n = some (Builtins.Error.constructor n) := by
  simp only [errorNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> rfl

/-- An intrinsic error constructor is a constructor. -/
theorem run_isConstructor_error {W : StoreTy} {l : Loc} {o : Obj} {n : String} (ho : s.obj? l = some o)
    (hok : ObjOK W s o (.intrinsic n)) (hn : n ∈ errorNames) : run (isConstructor (.object l)) s = (.ok true, s) := by
  simp [isConstructor, run_bind, run_getObj ho, hok.1, findBuiltin_error hn, Builtins.Error.constructor]

/-- Constructing with an intrinsic error constructor creates the error with the realm's prototype. -/
theorem run_construct_error {W : StoreTy} {m : Nat} {l : Loc} {o : Obj} {n : String} {vs : List Value}
    (hr : RealmOK W s) (ho : s.obj? l = some o) (hok : ObjOK W s o (.intrinsic n)) (hn : n ∈ errorNames)
    (hm : arg vs 0 = .undefined ∨ ∃ str, arg vs 0 = .string str) (h1 : arg vs 1 = .undefined) :
    run (construct (m + 1) (.object l) vs (.object l)) s = (.ok (.object s.objs.size),
      { s with objs := s.objs.push (constructedError (errorPrototypeOf s.intrinsics n) (messageOf (arg vs 0))) }) := by
  obtain ⟨w, e, c, hown, _⟩ := hok.2.2 hn
  obtain ⟨po, hpo, hpk, _⟩ := hr.errorProtos n hn
  have hget : Logic.getPropP s l (ofString "prototype") = some (.object (errorPrototypeOf s.intrinsics n)) := by
    unfold Logic.getPropP
    rw [show PropertyKey.string (ofString "prototype") = PropertyKey.ofString "prototype" from rfl,
      Logic.findPropertyP_own ho hown]
    rfl
  have hproto : ∀ d, run (getPrototypeFromConstructor (callFunction m) l d) s =
      (.ok (errorPrototypeOf s.intrinsics n), s) := by
    intro d
    simp [getPrototypeFromConstructor, run_bind, Logic.run_getProp hget, checkPrototype, run_getObj hpo, hpk]
  simp only [construct, run_bind, run_getObj ho, hok.1, findBuiltin_error hn, Builtins.Error.constructor,
    Option.bind_some, Builtins.Error.intrinsicPrototype, JS.intrinsics, Logic.run_get, run_pure]
  rw [hproto]
  exact run_errorCreate hm h1

end create

/-- Argument lists of expressions evaluate to as many values. -/
theorem evalElems_length {env : EnvLoc} : ∀ {m : Nat} {args : List ArrayElem} {s : State}
    {vals : List (Option Value)} {s' : State}, (∀ el ∈ args, ∃ e, el = .expr e) →
    run (evalElems m env args) s = (.ok vals, s') → vals.length = args.length
  | 0, _, _, _, _, _, h => by simp [evalElems, run_throw] at h
  | _ + 1, [], s, vals, s', _, h => by
    simp only [evalElems, run_pure, Prod.mk.injEq, Except.ok.injEq] at h
    rw [← h.1]; rfl
  | m + 1, el :: rest, s, vals, s', he, h => by
    obtain ⟨e, rfl⟩ := he el (by simp)
    simp only [evalElems, run_bind, pure_bind] at h
    revert h
    rcases run (evalExpr m env e) s with ⟨r, s₁⟩
    rcases r with _ | v
    · intro h; cases h
    · simp only
      rcases hr : run (evalElems m env rest) s₁ with ⟨r', s₂⟩
      rcases r' with _ | vs
      · intro h; cases h
      · simp only [run_pure, Prod.mk.injEq, Except.ok.injEq, and_imp]
        intro h _
        rw [← h, List.length_append, evalElems_length (fun el hel => he el (by simp [hel])) hr]
        simp; omega

/-- An outcome's normal result has a property it is known to have. -/
theorem Out.with_result {α : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm : Summary} {inits : List String}
    {R : StoreTy → α → State → Prop} {P : α → Prop} {o : Except Abort α × State}
    (h : Out W s env sm inits R o) (hp : ∀ a s', o = (.ok a, s') → P a) :
    Out W s env sm inits (fun W' a s' => R W' a s' ∧ P a) o := by
  rcases o with ⟨r, s'⟩
  rcases r with e | a
  · cases e <;> exact h
  · obtain ⟨W', hst, hr⟩ := h
    exact ⟨W', hst, hr, hp a s' rfl⟩

theorem intrinsicConstruct_error {n : String} {ps : List Ty} (h : intrinsicConstruct n = some ps) :
    n ∈ errorNames ∧ ps = [optString] := by
  unfold intrinsicConstruct at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- Arguments without a rest parameter are expressions. -/
theorem HasArgs.exprs {Γ : Ctx} : ∀ {Φ : Fl} {args : List ArrayElem} {ps : List Ty} {Φa : Fl},
    HasArgs Γ Φ args ps none Φa → ∀ el ∈ args, ∃ e, el = .expr e
  | _, [], _, _, _ => fun _ h => by cases h
  | _, _ :: _, _, _, h => by
    cases h with
    | expr _ _ hrest =>
      intro el hel
      rcases List.mem_cons.mp hel with rfl | hel
      · exact ⟨_, rfl⟩
      · exact hrest.exprs el hel
    | extra _ _ hrest =>
      intro el hel
      rcases List.mem_cons.mp hel with rfl | hel
      · exact ⟨_, rfl⟩
      · exact hrest.exprs el hel

section safe

variable {Γ : Ctx} {σ : List (String × Ty)} {Φ : Flow} {W : StoreTy} {s : State} {env : EnvLoc}

/-- `new E(message)` with an intrinsic error constructor. -/
theorem safe_construct {P : Expr → Prop} {k : Nat} (ih : ∀ j ≤ k, ExprSafe P j)
    (hargs : ∀ n < k, ArgsSafe P n) {callee : Expr} {args : List ArrayElem} (hPc : P callee)
    (hP : ∀ el ∈ args, ∃ e, (el = .expr e ∨ el = .spread e) ∧ P e) {n : String} {c : Option Ty}
    {ps : List Ty} {t f Φa : Fl} (hdc : HasType Γ (some Φ) callee (.intrinsic n c) t f)
    (hps : intrinsicConstruct n = some ps) (hlen : args.length ≤ ps.length)
    (ha : HasArgs Γ (Fl.val t f) args ps none Φa) (hc : Γ.Covers (Expr.new callee args).summary)
    (ht : Typed W s env Γ σ Φ) :
    Out W s env (Expr.new callee args).summary [] (ExprR env Γ σ .unknown Φa Φa)
      (run (evalExpr (k + 1) env (.new callee args)) s) := by
  obtain ⟨hn, rfl⟩ := intrinsicConstruct_error hps
  cases k with
  | zero => simp only [evalExpr, run_bind, run_throw]; trivial
  | succ m =>
  simp only [evalExpr]
  rw [show (Expr.new callee args).summary =
    callee.summary ++ ArrayElem.summaries args ++ { calls := true } by simp only [Expr.summary]] at hc ⊢
  refine Out.bind_into (sm₂ := ArrayElem.summaries args ++ { calls := true }) ht.store ht.env
    (ih (m + 1) (Nat.le_refl _) hPc hdc hc.left.left ht) (fun W₁ fv s₁ hst ⟨hfv, hft, hff⟩ => ?_)
    (fun y hy => by simp only [Summary.append_assigned, List.mem_append, or_assoc] at hy ⊢; exact hy)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true, or_assoc] at h ⊢; exact h)
  obtain ⟨Φ₁, heq, hf₁⟩ := (hff.val hst.ok).some_of
  rw [heq] at ha
  have ht₁ := ht.next hst hf₁
  have hexprs := ha.exprs
  simp only [evalArgs, bind_assoc]
  refine Out.bind_into (sm₂ := { calls := true }) ht₁.store ht₁.env
    ((hargs m (by omega) args (m := m) (by omega) hP ha hc.left.right ht₁).with_result
      (P := fun vals => vals.length = args.length) fun vals s' h => evalElems_length hexprs h)
    (fun W₂ vals s₂ hst₂ ⟨⟨vs, hvs, hargs', hvv, hfa⟩, hvl⟩ => ?_)
    (fun y hy => by simp only [Summary.append_assigned, List.mem_append] at hy ⊢; exact hy)
    (fun h => by simp only [Summary.append_calls, Bool.or_eq_true] at h ⊢; exact h)
  subst hvs
  simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id', pure_bind]
  have hs₂ := hst₂.ok
  have hr₂ := (ht₁.library.step hst₂).toRealmOK
  rw [Ty.subst_intrinsic] at hft
  obtain ⟨l, o, rfl, _, ho, hok⟩ := (ValueHasType.mono hst₂.ext _ hft).intrinsic_obj hs₂
  rw [run_bind, run_isConstructor_error ho hok hn]
  simp only [↓reduceIte]
  have hm : arg vs 0 = .undefined ∨ ∃ str, arg vs 0 = .string str := by
    cases vs with
    | nil => exact .inl rfl
    | cons v _ =>
      have := hargs'.1
      simp only [optString, Ty.subst_union, List.map_cons, List.map_nil, Ty.subst_string, Ty.subst_undefined,
        ValueHasType, AnyHasType] at this
      rcases this with ⟨str, rfl⟩ | rfl | h
      · exact .inr ⟨str, rfl⟩
      · exact .inl rfl
      · exact h.elim
  have h1 : arg vs 1 = .undefined := by
    simp only [List.length_map] at hvl
    match vs, hvl with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, h => simp at h hlen; omega
  rw [run_construct_error hr₂ ho hok hn hm h1]
  obtain ⟨po, hpo, _, _⟩ := hr₂.errorProtos n hn
  have hwf : Logic.ObjWF { s₂ with objs := s₂.objs.push (constructedError (errorPrototypeOf s₂.intrinsics n)
      (messageOf (arg vs 0))) } s₂.objs.size (constructedError (errorPrototypeOf s₂.intrinsics n) (messageOf (arg vs 0))) := by
    refine ⟨fun q hq => ?_, fun kp hkp => ?_, trivial⟩
    · simp only [constructedError, Option.some.injEq] at hq
      subst hq; exact obj?_lt hpo
    · cases hmsg : messageOf (arg vs 0) <;> simp [constructedError, hmsg] at hkp
      subst hkp; trivial
  have hg := Grows.push s₂ (constructedError (errorPrototypeOf s₂.intrinsics n) (messageOf (arg vs 0)))
  refine ⟨W₂, hg.step hs₂ (hs₂.cells.pushObj hwf)
    (ClosuresFrom.push s₂ _ (by simp [constructedError])) env _ [], by simp [Value.Valid], by rw [Ty.subst_unknown]; trivial, ?_⟩
  simp only [ite_self]
  exact hg.envMatches hfa

end safe

end JS.Types
