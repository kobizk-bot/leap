import JS.Logic.Frame

namespace JS.Logic

/-- String length counts UTF-16 code units. -/
theorem getMemberP_string_length (s : State) (text : JSString) :
    getMemberP s (.string text) (.string (JSString.ofString "length")) =
      some (.number (.ofNat text.length)) := by
  simp [getMemberP, propertyKeyP, primitiveOwnProperty?, lengthKey]

/-- String indexing returns a single UTF-16 code unit, including lone surrogates. -/
theorem getMemberP_string_index (s : State) (text : JSString) {i : Nat}
    (hs : text.length ≤ 2^32 - 1) (hi : i < text.length) :
    getMemberP s (.string text) (.number (.ofNat i)) =
      some (.string ⟨[text.units[i]]⟩) := by
  have hindex : i < 2^32 - 1 := by omega
  simp only [getMemberP, propertyKeyP, Option.bind_some,
    Number.toJSString_ofNat (show i < 2^52 by omega), primitiveOwnProperty?]
  have hne := PropertyKey.ofNat_ne_lengthKey hindex
  change PropertyKey.string (JSString.ofNat i) ≠ .string lengthKey at hne
  have hidx : (PropertyKey.string (JSString.ofNat i)).isArrayIndex? = some i :=
    PropertyKey.isArrayIndex?_ofNat hindex
  simp only [hne, ↓reduceIte, hidx, Option.bind_some,
    JSString.codeUnitAt?, List.getElem?_eq_getElem hi, Option.map_some, JSString.ofCodeUnit]

end JS.Logic

namespace JS.Logic
open JSString (ofString)

/-- Reading a data method from the prototype of a primitive string. -/
theorem run_getPropOf_string {s : State} {call : CallFn} {text : JSString}
    {key : PropertyKey} {v : Value}
    (hn : primitiveOwnProperty? (.string text) key = none)
    (hv : getPropP s s.intrinsics.stringPrototype key = some v) :
    run (getPropOf call (.string text) key (.string text)) s = (.ok v, s) := by
  simp only [getPropP, Option.bind_eq_some_iff] at hv
  obtain ⟨p, hp, hv⟩ := hv
  simp only [getPropOf, findPrimitiveProperty?, hn, primitivePrototype, bind_assoc, pure_bind]
  simp only [run_bind, intrinsics, run_get, run_pure, run_findProperty hp]
  cases p with
  | none => cases hv; rfl
  | some p => cases p <;> simp_all [propertyValue]

/-- A string method call keeps its primitive receiver as `this`. -/
theorem evalExpr_call_string {s : State} {env : EnvLoc} {Q : Post Value}
    {obj : Expr} {name : String} {args : List ArrayElem} {text : JSString} {f : Value}
    (hobj : evalPure s env obj = some (.string text))
    (hn : primitiveOwnProperty? (.string text) (.string (ofString name)) = none)
    (hf : getPropP s s.intrinsics.stringPrototype (ofString name) = some f)
    (h : Total (evalArgs · env args) (Q.call f (.string text)) s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine ⟨_, evalPure_converges obj hobj, ?_⟩
  show Total _ Q s
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf_string hn hf) ?_
  -- The call tail is shared with the object-member rule.
  apply Total.bind
  refine Total.mono h.succ (fun argv σ ⟨hc, ht⟩ => ?_) (fun _ _ h => h)
  show Total _ Q σ
  refine Total.bind_run (fun _ => run_isCallable hc) ?_
  simpa using ht.succ

/-- An own data property determines ordinary lookup. -/
theorem getPropP_own {s : State} {l : Loc} {o : Obj} {key : PropertyKey} {v : Value}
    {w e c : Bool} (ho : s.obj? l = some o) (hp : o.ownProperty? key = some (.data v w e c)) :
    getPropP s l key = some v := by
  rw [getPropP, findPropertyP_eq]
  simp [ho, hp]

/-- The certified string method is found on `String.prototype`. -/
theorem World.stringMethod {s : State} (hw : World s) {name : String}
    (hn : name ∈ stringMethodNames) :
    ∃ f fo, getPropP s s.intrinsics.stringPrototype (ofString name) = some (.object f) ∧
      s.obj? f = some fo ∧ fo.kind = .builtin ("String.prototype." ++ name) := by
  obtain ⟨o, ho, hm⟩ := hw.realm.stringPrototype
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := hm name hn
  exact ⟨f, fo, getPropP_own ho hp, hf, hk⟩

end JS.Logic

namespace JS.Logic
open JSString (ofString)
open Builtins.String

/-- UTF-16 slicing at the positions used by JavaScript's String.prototype.slice. -/
def sliceString (text : JSString) (start stop : Number) : JSString :=
  let lo := relative start.toIntegerOrInfinity text.length
  let hi := max lo (relative stop.toIntegerOrInfinity text.length)
  ⟨(text.units.drop lo).take (hi - lo)⟩

set_option maxRecDepth 100000 in
theorem findBuiltin_string_slice :
    findBuiltin "String.prototype.slice" = some
      { name := "String.prototype.slice", call := fun _ => stringSection true } := rfl

set_option maxRecDepth 100000 in
theorem findBuiltin_string_search {name : String}
    (hn : name = "startsWith" ∨ name = "includes" ∨ name = "indexOf") :
    findBuiltin ("String.prototype." ++ name) = some
      { name := "String.prototype." ++ name, call := fun _ => search name } := by
  rcases hn with rfl | rfl | rfl <;> rfl

theorem run_string_slice {s : State} {call : CallFn} (text : JSString) (start stop : Number) :
    run (stringSection true call (.string text) [.number start, .number stop]) s =
      (.ok (.string (sliceString text start stop)), s) := by
  simp [stringSection, receiver, arg, toJSString, primitiveToString, toNumber, sliceString]

theorem run_string_search {s : State} {call : CallFn} (text needle : JSString) {name : String}
    (hn : name = "startsWith" ∨ name = "includes" ∨ name = "indexOf") :
    run (search name call (.string text) [.string needle]) s =
      (.ok (searchResult name text needle 0), s) := by
  have hz : Number.nan.toIntegerOrInfinity = Number.posZero := by decide +kernel
  have hf : Number.posZero.isFinite = true := by decide +kernel
  have hi : integer Number.posZero = 0 := by decide +kernel
  have hmin : min (text.length : Int) 0 = 0 := by omega
  rcases hn with rfl | rfl | rfl <;>
    simp [search, receiver, Builtins.RegExp.isRegExp, arg, toJSString, primitiveToString, toNumber,
      hz, clamp, hf, hi, hmin]

/-- A certified string built-in called with arguments that have no effects. -/
theorem evalExpr_string_builtin {s : State} {env : EnvLoc} {Q : Post Value}
    {obj : Expr} {args : List ArrayElem} {text : JSString} {vs : List Value} {name : String}
    {b : Builtin} {v : Value} (hw : World s)
    (hn : name ∈ stringMethodNames)
    (hown : primitiveOwnProperty? (.string text) (ofString name) = none)
    (hb : findBuiltin ("String.prototype." ++ name) = some b)
    (hobj : evalPure s env obj = some (.string text))
    (hargs : evalPureArgs s env args = some vs)
    (hrun : ∀ k, run (b.call k (callFunction k) (.string text) vs) s = (.ok v, s))
    (hq : Q.ok v s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  obtain ⟨f, fo, hf, hfo, hk⟩ := hw.stringMethod hn
  refine evalExpr_call_string hobj hown hf (evalArgs_pure hargs ?_)
  exact ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩,
    callFunction_builtin hfo hk hb (Total.of_forall hrun hq)⟩

end JS.Logic

namespace JS.Logic
open Builtins.String

theorem run_string_slice_default {s : State} {call : CallFn} (text : JSString) (start : Number)
    (hs : text.length ≤ 2^53) :
    run (stringSection true call (.string text) [.number start]) s =
      (.ok (.string (sliceString text start (.ofNat text.length))), s) := by
  simp [stringSection, receiver, arg, toJSString, primitiveToString, toNumber, sliceString,
    Number.toIntegerOrInfinity_ofNat hs]

end JS.Logic
