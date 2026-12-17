import JS.Shallow.Construct

/-!
# Exceptions and absent results

`throw new Error(message)` constructs an error through the realm's `Error` constructor, which
the global `Error` names (`ErrorEnv`), and throws it: the shallow model returns `Thrown.throw`,
which stands for the thrown exception. `return undefined` and `return x` for an object variable
`x` in a function returning `T | undefined`.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## The realm's `Error` -/

/-- The object `eo` is the realm's `Error` constructor, whose `prototype` is an object that is not
a module namespace. -/
def ErrorRealm (s : State) (eo : Loc) : Prop :=
  ∃ o w e c p po, s.obj? eo = some o ∧ o.kind = .builtin "Error" ∧
    o.ownProperty? (ofString "prototype") = some (.data (.object p) w e c) ∧ s.obj? p = some po ∧ NotNamespace po

/-- From the closure's environment `menv` of `s₀`, `Error` names `eo`, the realm's constructor. -/
def ErrorEnv (s₀ : State) (menv : EnvLoc) (realm : State) (eo : Loc) : Prop :=
  lookupVar s₀ menv "Error" = some (.object eo) ∧ ErrorRealm realm eo

theorem ErrorRealm.kept {s s' : State} {eo : Loc} (h : ErrorRealm s eo) (hx : Kept s s') : ErrorRealm s' eo := by
  obtain ⟨o, w, e, c, p, po, ho, hk, hp, hpo, hns⟩ := h
  exact ⟨o, w, e, c, p, po, (hx.obj eo (lt_of_obj? ho)).trans ho, hk, hp, (hx.obj p (lt_of_obj? hpo)).trans hpo, hns⟩

theorem ErrorEnv.keepsBut {s s' realm : State} {menv : EnvLoc} {eo : Loc} {owned : List Loc}
    (h : ErrorEnv s menv realm eo) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    ErrorEnv s' menv realm eo :=
  ⟨lookupVar_keepsBut h.1 hk hm, h.2⟩

/-- The error object `new Error(message)` creates with the prototype `p`. -/
def errorObj (p : Loc) (msg : JSString) : Obj :=
  { kind := .error, proto := some p, unmodelled := [ofString "stack"],
    props := [(.string (ofString "message"), .data (.string msg) (enumerable := false))] }

set_option maxRecDepth 100000 in
theorem findBuiltin_Error : findBuiltin "Error" = some (Builtins.Error.constructor "Error") := rfl

section eval

variable {s : State} {env : EnvLoc}

theorem converges_newError {msg : JSString} {eo : Loc} (hE : lookupVar s env "Error" = some (.object eo))
    (hR : ErrorRealm s eo) : ∃ p, p < s.objs.size ∧
      Converges (evalExpr · env (.new (.ident "Error") [.expr (.str msg)])) s
        (.ok (.object s.objs.size), { s with objs := s.objs.push (errorObj p msg) }) := by
  obtain ⟨o, w, e, c, p, po, ho, hk, hp, hpo, hns⟩ := hR
  have hp' : getPropP s eo (ofString "prototype") = some (.object p) := by
    rw [getPropP, findPropertyP_own ho hp]; rfl
  refine ⟨p, lt_of_obj? hpo, Converges.of_total_ok ?_⟩
  apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr]
  apply Total.bind
  refine Total.of_converges (evalP_converges (.ident "Error") (by simpa [evalP] using hE)) ?_
  apply Total.bind
  refine Total.of_converges (converges_args₁ (evalP_converges (.str msg) rfl)) ?_
  apply Total.of_succ
  refine Total.of_forall (o := (.ok _, _)) (fun k => ?_) ⟨rfl, rfl⟩
  have hcp : run (checkPrototype p) s = (.ok (), s) := by
    simp only [NotNamespace] at hns
    simp only [checkPrototype, run_bind, run_getObj hpo]
    cases hka : po.kind <;> simp_all
  simp [isConstructor, run_bind, run_getObj ho, hk, findBuiltin_Error, Builtins.Error.constructor, construct,
    getPrototypeFromConstructor, run_getProp hp', hcp, Builtins.Error.create, run_allocObj, arg,
    Builtins.Error.intrinsicPrototype, intrinsics, toJSString, primitiveToString]
  simp [defineBuiltinProperty, modifyObj, run_bind, run_map, getObj, setObj, State.obj?, errorObj,
    Array.set!_eq_setIfInBounds, push_setIfInBounds]

theorem evalLabeled_throw {labels : List String} {e : Expr} {Q : StmtPost}
    (h : Total (evalExpr · env e) ⟨Q.throw, Q.throw⟩ s) : Total (evalLabeled · env labels (.throw e)) Q.post s := by
  apply Total.of_succ
  apply Total.bind
  exact Total.mono h (fun v s' hv => Total.of_forall (o := (.error (.throw v), s')) (fun _ => rfl) hv)
    (fun _ _ h => h)

end eval

section stmts

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- `throw new Error(message)` in a function that may throw. -/
theorem sim_throwError {α : Type} [Ret α] {eo : Loc} (hE : ErrorEnv Δ.s₀ Δ.menv Δ.realm eo)
    (hn : "Error" ∉ names scs) (msg : JSString) :
    Sim Δ scs (.throw (.new (.ident "Error") [.expr (.str msg)]))
      (SM.ret (σ := σ) (ρ := Thrown α) fun _ => some .throw) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ _
  obtain ⟨p, hp, hconv⟩ := converges_newError (msg := msg) (hr.lookupGlobal hE.1 hn (by decide))
    (hE.2.kept hr.realm.kept)
  have hwf : ObjWF { st with objs := st.objs.push (errorObj p msg) } st.objs.size (errorObj p msg) :=
    ⟨fun q hq => by simp [errorObj] at hq; subst hq; exact hp,
     fun kp hkp => by simp [errorObj] at hkp; subst hkp; simp [Property.Valid, Value.Valid], trivial⟩
  have hr' := hr.extend (hr.world.pushObj hwf) (Extends.pushObj _) rfl
  show Total _ (outPost Δ (E :: es) scs (· = scs) (.ret Thrown.throw s)).post st
  exact evalStmt_labeled (evalLabeled_throw (Total.of_converges hconv ⟨rfl, L, scs, rfl, hr'⟩))

/-- `return undefined` from a function returning `T | undefined` for an object type `T`. -/
theorem sim_return_undefined {α : Type} [Shape α] :
    Sim Δ scs (.return (some .undefined)) (SM.ret (σ := σ) (ρ := Option α) fun _ => some none) scs (· = scs) := by
  intro E es s st ⟨L, hr⟩ _
  exact evalStmt_labeled (evalLabeled_return (Total.of_converges (evalP_converges .undefined rfl)
    ⟨L, scs, rfl, hr, rfl⟩))

/-- `return x` for an object variable `x` from a function returning `T | undefined`. -/
theorem sim_return_someObj {α : Type} [Shape α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = Shape.toS (get s)) (hfv : sl.var ∉ Δ.frozenVars) :
    Sim Δ scs (.return (some (.ident (VarNames.name sl.var)))) (SM.ret (ρ := Option α) fun s => some (some (get s)))
      scs (· = scs) := by
  intro E es s σ' ⟨L, hr⟩ _
  have hl := hr.read_obj hsl hinit (hget s) (Shape.obj _)
  obtain ⟨hd, -, -, horig⟩ := hr.objs sl.var ⟨sl, hsl, rfl, hinit⟩ (by rw [hget]; exact Shape.obj _)
  rw [hget] at hd
  exact evalStmt_labeled (evalLabeled_return (Total.of_converges
    (evalP_converges (.ident _) (v := .object (L sl.var)) (by simpa [evalP] using hl))
    ⟨L, scs, rfl, hr, L sl.var, rfl, hd, horig hfv⟩))

end stmts

end JS.Shallow
