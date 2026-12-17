import JS.Types.Safety.Library

/-!
# Operations

Outcomes of the interpreter's primitive operations in typed states: throwing a native error,
and reading a binding.
-/

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_bind_error run_get run_set run_throw lookupBinding)
open _root_.JS.JSString (ofString)

/-- The prototype of the native errors of a kind. -/
def errorProto (i : Intrinsics) : ErrorKind → Loc
  | .type => i.typeErrorPrototype
  | .range => i.rangeErrorPrototype
  | .reference => i.referenceErrorPrototype
  | .syntax => i.syntaxErrorPrototype

/-- The error object `throwError` allocates. -/
def errorObj (i : Intrinsics) (kind : ErrorKind) : Obj :=
  { kind := .error, proto := some (errorProto i kind), unmodelled := [ofString "message", ofString "stack"] }

theorem run_throwError {α : Type} (kind : ErrorKind) (msg : String) (s : State) :
    run (throwError kind msg : M α) s =
      (.error (.throw (.object s.objs.size)), { s with objs := s.objs.push (errorObj s.intrinsics kind) }) := by
  cases kind <;> simp [throwError, newError, errorPrototype, allocObj, JS.intrinsics, run_bind,
    run_get, run_set, run_throw, errorProto, errorObj]

theorem errorProto_lt {W : StoreTy} {s : State} (hl : RealmOK W s) (kind : ErrorKind) :
    errorProto s.intrinsics kind < s.objs.size := by
  have h := hl.exist
  cases kind <;> simp_all [errorProto]

theorem cells_pushError {W : StoreTy} {s : State} (hs : StoreOK W s) (hl : RealmOK W s)
    (kind : ErrorKind) : Logic.CellsWF { s with objs := s.objs.push (errorObj s.intrinsics kind) } :=
  hs.cells.pushObj ⟨fun p hp => by cases hp; exact errorProto_lt hl kind,
    fun _ h => by simp [errorObj] at h, trivial⟩

/-- Throwing a native error is a typed step. -/
theorem Out.throwError {α : Type} {W : StoreTy} {s : State} {env : EnvLoc} {sm : Summary}
    {inits : List String} {R : StoreTy → α → State → Prop} (hs : StoreOK W s) (hl : RealmOK W s)
    (kind : ErrorKind) (msg : String) : Out W s env sm inits R (run (JS.throwError kind msg : M α) s) := by
  rw [run_throwError]
  exact ⟨W, (Grows.push s _).step hs (cells_pushError hs hl kind)
    (ClosuresFrom.push s _ (fun _ h => by simp [errorObj] at h)) env sm inits, by simp [Value.Valid]⟩

/-- Resolution as the logic's `lookupBinding`, in a well-formed state. -/
theorem BindingAt.lookupBinding {W : StoreTy} {s : State} {env l : EnvLoc} {x : String}
    {b : Binding} (hs : StoreOK W s) (h : BindingAt s env x l b) :
    lookupBinding s env x = some (l, b) := by
  obtain ⟨hr, e, he, hb⟩ := h
  induction hr with
  | here he' _ =>
    cases Option.some.inj (he'.symm.trans he)
    exact Logic.lookupBinding_here he hb
  | outer he' hx hu ho _ ih =>
    rw [Logic.lookupBinding_outer he' (Option.isNone_iff_eq_none.mp hx) hu ho
      ((hs.cells.envs _ _ he').outer _ ho)]
    exact ih he hb

/-- The message of the ReferenceError that reading a binding of the record `l` in its temporal dead
zone throws: about the binding, or about the binding an import binding imports. -/
def tdzMessage (s : State) (l : EnvLoc) (x : String) : String :=
  match (s.env? l).bind (·.indirect.lookup x) with
  | some (_, y) => s!"Cannot access '{y}' before initialization"
  | none => s!"Cannot access '{x}' before initialization"

/-- Reading a typed binding without a value (`bindingValue`) throws a ReferenceError: the binding,
or for an import binding the binding it imports, is in its temporal dead zone. -/
theorem run_getBinding_none {W : StoreTy} {s : State} {env l : EnvLoc} {x : String} {b : Binding}
    {bs : List (String × Ty)} (hs : StoreOK W s) (h : BindingAt s env x l b) (hl : W.envs l = some bs)
    (hv : bindingValue s l x b = none) :
    run (getBinding env x) s = run (JS.throwError .reference (tdzMessage s l x) : M Value) s := by
  obtain ⟨r, hr, hb⟩ := Logic.lookupBinding_record (h.lookupBinding hs)
  obtain ⟨e, he, himp⟩ := hs.imports l bs hl
  rw [hr] at he
  cases he
  have hbv : b.value = none := by
    cases hb' : b.value with
    | none => rfl
    | some w => rw [bindingValue_of_value hb'] at hv; cases hv
  cases hx : r.indirect.lookup x with
  | none =>
    have hm : tdzMessage s l x = s!"Cannot access '{x}' before initialization" := by
      simp [tdzMessage, hr, hx]
    rw [hm]
    simp [getBinding, run_bind, Logic.run_resolve (h.lookupBinding hs), Logic.run_getEnv hr, hb, hbv, hx]
  | some p =>
    obtain ⟨t, y⟩ := p
    obtain ⟨_, _, et, _, _, _, _, het, _, hy⟩ := (himp x t y hx).target
    obtain ⟨b', hy'⟩ := Option.isSome_iff_exists.mp hy
    have hb'v : b'.value = none := by
      cases hv' : b'.value with
      | none => rfl
      | some w => simp [bindingValue, hbv, hr, hx, het, hy', hv'] at hv
    have hm : tdzMessage s l x = s!"Cannot access '{y}' before initialization" := by
      simp [tdzMessage, hr, hx]
    rw [hm]
    simp [getBinding, targetBindingValue, run_bind, Logic.run_resolve (h.lookupBinding hs),
      Logic.run_getEnv hr, Logic.run_getEnv het, hb, hbv, hx, hy', hb'v]

/-- Reading a binding with a value (`bindingValue`): its own, or for an import binding the value of
the binding it imports. -/
theorem run_getBinding_some {W : StoreTy} {s : State} {env l : EnvLoc} {x : String} {b : Binding}
    {v : Value} (hs : StoreOK W s) (h : BindingAt s env x l b) (hv : bindingValue s l x b = some v) :
    run (getBinding env x) s = (.ok v, s) := by
  cases hbv : b.value with
  | some w =>
    rw [bindingValue_of_value hbv] at hv
    cases hv
    exact Logic.run_getBinding (h.lookupBinding hs) hbv
  | none =>
    obtain ⟨r, hr, hb⟩ := Logic.lookupBinding_record (h.lookupBinding hs)
    obtain ⟨e, t, y, et, b', he, hx, het, hy, hv'⟩ := bindingValue_import hbv hv
    rw [hr] at he
    cases he
    simp [getBinding, targetBindingValue, run_bind, Logic.run_resolve (h.lookupBinding hs),
      Logic.run_getEnv hr, Logic.run_getEnv het, hb, hbv, hx, hy, hv', Logic.run_pure]

end JS.Types

namespace JS.Types

open JS.Logic (run run_bind run_bind_ok run_get)

/-- The record that holds the `this` binding `env` resolves to, and the binding. -/
inductive ThisAt (s : State) : EnvLoc → EnvLoc → ThisBinding → Prop
  | here : s.env? env = some e → e.thisBinding = some tb → ThisAt s env env tb
  | outer : s.env? env = some e → e.thisBinding = none → e.outer = some o → ThisAt s o l tb →
      ThisAt s env l tb

theorem ThisIs.thisAt {s : State} {env : EnvLoc} {v : Value} (h : ThisIs s env v) :
    ∃ l tb, ThisAt s env l tb ∧ tb.value = some v := by
  induction h with
  | here he ht hv => exact ⟨_, _, .here he ht, hv⟩
  | outer he ht ho _ ih =>
    obtain ⟨l, tb, h, hv⟩ := ih
    exact ⟨l, tb, .outer he ht ho h, hv⟩

theorem ThisAt.lt {s : State} {env l : EnvLoc} {tb : ThisBinding}
    (h : ThisAt s env l tb) : env < s.envs.size := by
  cases h with
  | here he => exact Logic.lt_of_env? he
  | outer he => exact Logic.lt_of_env? he

theorem run_getThisEnvironment {W : StoreTy} {s : State} {env l : EnvLoc} {tb : ThisBinding}
    (hs : StoreOK W s) (h : ThisAt s env l tb) :
    run (getThisEnvironment env) s = (.ok (l, tb), s) := by
  rw [getThisEnvironment, run_bind_ok run_get]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine Logic.run_bind_forIn_walk (rank := id) (P := fun cur => ThisAt s cur l tb)
    (res := (l, tb)) _ _ ?_ _ ?_ _ _ h ?_
  · intro y cur hp
    cases hp with
    | here he ht =>
      left
      simp [run_bind, Logic.run_getEnv he, ht]
    | outer he ht ho hp' =>
      right
      refine ⟨_, (hs.cells.envs _ _ he).outer _ ho, hp', ?_⟩
      simp [run_bind, Logic.run_getEnv he, ht, ho]
  · intro c; rfl
  · have := h.lt
    simp [Std.Legacy.Range.size]; exact Nat.lt_succ_of_lt this

theorem run_resolveThis {W : StoreTy} {s : State} {env : EnvLoc} {v : Value} (hs : StoreOK W s)
    (h : ThisIs s env v) : run (resolveThis env) s = (.ok v, s) := by
  obtain ⟨l, tb, ht, hv⟩ := h.thisAt
  simp [resolveThis, run_bind, run_getThisEnvironment hs ht, ThisBinding.get, hv]

end JS.Types
