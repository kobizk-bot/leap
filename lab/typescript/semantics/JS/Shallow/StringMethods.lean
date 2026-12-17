import JS.Shallow.Closure
import JS.Shallow.ReadOnly

namespace JS.Logic
open JSString (ofString)

/-- A string method call evaluates its receiver before resolving the prototype method. -/
theorem evalExpr_call_stringE {s : State} {env : EnvLoc} {Q : Post Value}
    {obj : Expr} {name : String} {args : List ArrayElem}
    (h : Total (evalExpr · env obj) ⟨fun v st => ∃ text f,
      v = .string text ∧ primitiveOwnProperty? (.string text) (.string (ofString name)) = none ∧
      getPropP st st.intrinsics.stringPrototype (ofString name) = some f ∧
      Total (evalArgs · env args) (Q.call f (.string text)) st, Q.throw⟩ s) :
    Total (evalExpr · env (.call (.member obj name) args)) Q s := by
  apply Total.of_succ; apply Total.of_succ
  conv => enter [1, k]; simp only [evalExpr, evalRef, getRef, bind_assoc, pure_bind, Ref.thisValue]
  apply Total.bind
  refine Total.mono h (fun v st hv => ?_) (fun _ _ h => h)
  obtain ⟨text, f, rfl, hn, hf, hargs⟩ := hv
  show Total _ Q st
  conv => enter [1, k]; simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
  refine Total.bind_run (fun _ => run_toPropertyKey (key := .string (ofString name)) rfl) ?_
  refine Total.bind_run (fun _ => run_getPropOf_string hn hf) ?_
  apply Total.bind
  refine Total.mono hargs.succ (fun argv st' ⟨hc, ht⟩ => ?_) (fun _ _ h => h)
  refine Total.bind_run (fun _ => run_isCallable hc) ?_
  simpa using ht.succ

end JS.Logic

namespace JS.Shallow
open JS.Logic
open JSString (ofString)

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- Arguments certified by the pure evaluator evaluate in the same state. -/
theorem evalElems_evalP {s : State} {env : EnvLoc} {Q : Post (List (Option Value))} :
    ∀ {args : List Expr} {vs : List Value}, args.map (evalP s env) = vs.map some →
      Q.ok (vs.map some) s → Total (evalElems · env (args.map ArrayElem.expr)) Q s
  | [], [], _, hq => evalElems_nil hq
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | e :: rest, v :: vs, h, hq => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact evalElems_expr (Total.of_converges (evalP_converges e h.1) (evalElems_evalP h.2 hq))

/-- A list of arguments certified by the pure evaluator. -/
theorem evalArgs_evalP {s : State} {env : EnvLoc} {Q : Post (List Value)} {args : List Expr}
    {vs : List Value} (h : args.map (evalP s env) = vs.map some) (hq : Q.ok vs s) :
    Total (evalArgs · env (args.map ArrayElem.expr)) Q s :=
  evalArgs_total (evalElems_evalP h (by simpa [Function.comp_def] using hq))

/-- A certified string built-in on a receiver that writes no shallow state. -/
theorem simER_stringBuiltin {α : Type} [Prim α] {e : Expr} {args : List Expr}
    {fr : σ → Option (JSString × σ)} {fa : σ → Option (List Value)} {name : String} {b : Builtin}
    (hr : SimER Δ scs e fr) (ha : SimVals Δ scs args fa)
    (hn : name ∈ stringMethodNames)
    (hown : ∀ t, primitiveOwnProperty? (.string t) (ofString name) = none)
    (hb : findBuiltin ("String.prototype." ++ name) = some b)
    (g : JSString → List Value → Option α)
    (hg : ∀ t vs a, g t vs = some a → ∀ st k,
      run (b.call k (callFunction k) (.string t) vs) st = (.ok (Enc.enc a), st)) :
    SimER Δ scs (.call (.member e name) (args.map ArrayElem.expr))
      (fun s => (fr s).bind fun p => (fa p.2).bind fun vs => (g p.1 vs).map fun a => (a, p.2)) := by
  intro L E es s st a s' hrep hm
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨⟨text, s₁⟩, hfr, vs, hfa, a', hg', rfl, rfl⟩ := hm
  obtain ⟨rfl, ht⟩ := hr L E es s st text s₁ hrep hfr
  refine ⟨rfl, evalExpr_call_stringE (Total.mono ht (fun v st₁ hv => ?_) (fun _ _ h => h))⟩
  obtain ⟨hv, _, hr₁, hx₁⟩ := hv
  change v = .string text at hv
  subst v
  obtain ⟨f, fo, hf, hfo, hk⟩ := hr₁.world.stringMethod hn
  refine ⟨text, .object f, rfl, hown text, hf, evalArgs_evalP (ha L E es s₁ st₁ vs hr₁ hfa).1 ?_⟩
  exact ⟨⟨f, fo, rfl, hfo, Or.inr ⟨_, hk⟩⟩,
      callFunction_builtin hfo hk hb (Total.of_forall (hg text vs a' hg' st₁)
        ⟨rfl, Prim.okay _, hr₁, hx₁⟩)⟩

end JS.Shallow

namespace JS.Shallow
open JS.Logic Builtins.String

/-- Slice or substring with the explicit JavaScript start and stop values. -/
def sectionString (slice : Bool) (text : JSString) (start stop : Number) : JSString :=
  let a := if slice then relative start.toIntegerOrInfinity text.length else (clamp start.toIntegerOrInfinity 0 text.length).toNat
  let b := if slice then relative stop.toIntegerOrInfinity text.length else (clamp stop.toIntegerOrInfinity 0 text.length).toNat
  let lo := if slice then a else min a b
  ⟨(text.units.drop lo).take (max a b - lo)⟩

/-- String section arguments; the omitted end uses the exact string length. -/
def sectionArgs (slice : Bool) (text : JSString) : List Value → Option JSString
  | [.number a] => if text.length ≤ 2^53 then some (sectionString slice text a (.ofNat text.length)) else none
  | [.number a, .number b] => some (sectionString slice text a b)
  | _ => none

set_option maxRecDepth 100000 in
theorem findBuiltin_stringSection (slice : Bool) :
    findBuiltin ("String.prototype." ++ if slice then "slice" else "substring") = some
      { name := "String.prototype." ++ if slice then "slice" else "substring", call := fun _ => stringSection slice } := by
  cases slice <;> rfl

theorem run_sectionArgs {slice : Bool} {text out : JSString} {vs : List Value}
    (h : sectionArgs slice text vs = some out) (st : State) (k : Nat) :
    run (stringSection slice (callFunction k) (.string text) vs) st = (.ok (.string out), st) := by
  cases vs with
  | nil => simp [sectionArgs] at h
  | cons a rest =>
    cases a <;> try { simp [sectionArgs] at h }
    rename_i a
    cases rest with
    | nil =>
      simp only [sectionArgs] at h
      split at h <;> try contradiction
      rename_i hs
      cases h
      simp [stringSection, receiver, arg, toJSString, primitiveToString, toNumber, sectionString,
        Number.toIntegerOrInfinity_ofNat hs]
    | cons b rest =>
      cases b <;> try { cases rest <;> simp [sectionArgs] at h }
      rename_i b
      cases rest with
      | cons _ _ => simp [sectionArgs] at h
      | nil =>
        simp only [sectionArgs, Option.some.injEq] at h
        subst out
        simp [stringSection, receiver, arg, toJSString, primitiveToString, toNumber, sectionString]

/-- ASCII case conversion, with the same code-unit mapping as the deep built-in. -/
def caseString (upper : Bool) (text : JSString) : JSString :=
  ⟨text.units.map fun c =>
    let n := c.toNat
    UInt16.ofNat (if upper && 97 ≤ n && n ≤ 122 then n - 32
      else if !upper && 65 ≤ n && n ≤ 90 then n + 32 else n)⟩

/-- The case-conversion model is defined on ASCII strings. -/
def caseArgs (upper : Bool) (text : JSString) (_vs : List Value) : Option JSString :=
  if text.units.all (fun c => c.toNat < 128) then some (caseString upper text) else none

set_option maxRecDepth 100000 in
theorem findBuiltin_stringCase (upper : Bool) :
    findBuiltin ("String.prototype." ++ if upper then "toUpperCase" else "toLowerCase") = some
      { name := "String.prototype." ++ if upper then "toUpperCase" else "toLowerCase", call := fun _ => changeCase upper } := by
  cases upper <;> rfl

theorem run_caseArgs {upper : Bool} {text out : JSString} {vs : List Value}
    (h : caseArgs upper text vs = some out) (st : State) (k : Nat) :
    run (changeCase upper (callFunction k) (.string text) vs) st = (.ok (.string out), st) := by
  simp only [caseArgs] at h
  split at h <;> try contradiction
  rename_i hs
  cases h
  simp [changeCase, receiver, toJSString, primitiveToString, caseString]
  split
  · rfl
  · rename_i hn
    exact (hn (by simpa using hs)).elim

/-- String addition on primitive encoded strings. -/
theorem binQ_sconcat : BinQ .add (fun (a b : JSString) => some (a ++ b)) := by
  intro a b c _ _ h
  cases h
  exact ⟨by simp [binaryQ, Enc.enc], trivial⟩

/-- Strict equality and inequality of primitive encoded strings. -/
theorem binQ_seq (neg : Bool) : BinQ (if neg then .strictNe else .strictEq)
    (fun (a b : JSString) => some (decide (a = b) != neg)) := by
  intro a b c _ _ h
  cases h
  refine ⟨?_, trivial⟩
  cases neg <;> simp [binaryQ, isStrictlyEqual, Enc.enc] <;> cases h : decide (a = b) <;> simp_all

end JS.Shallow

namespace JS.Shallow
open JS.Logic Builtins.String

/-- A one-string search with the default start position. -/
def searchArgs (includes : Bool) (text : JSString) : List Value → Option Bool
  | [.string needle] => some (if includes then (findPosition false text needle 0).isSome else matchesAt text needle 0)
  | _ => none

theorem run_searchArgs {incl : Bool} {text : JSString} {out : Bool} {vs : List Value}
    (h : searchArgs incl text vs = some out) (st : State) (k : Nat) :
    run (search (if incl then "includes" else "startsWith") (callFunction k) (.string text) vs) st =
      (.ok (.bool out), st) := by
  cases vs with
  | nil => simp [searchArgs] at h
  | cons v rest =>
    cases rest with
    | cons _ _ => simp [searchArgs] at h
    | nil =>
      cases v <;> try { simp [searchArgs] at h }
      rename_i needle
      cases incl <;> simp only [searchArgs, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h ⊢ <;>
        subst out <;> rw [run_string_search text needle (by simp)] <;> simp [searchResult]

/-- The first matching position, or `-1`, with the default start position. -/
def indexArgs (text : JSString) : List Value → Option Number
  | [.string needle] => some (sindexOf text needle)
  | _ => none

theorem run_indexArgs {text : JSString} {out : Number} {vs : List Value}
    (h : indexArgs text vs = some out) (st : State) (k : Nat) :
    run (search "indexOf" (callFunction k) (.string text) vs) st = (.ok (.number out), st) := by
  cases vs with
  | nil => simp [indexArgs] at h
  | cons v rest =>
    cases rest with
    | cons _ _ => simp [indexArgs] at h
    | nil =>
      cases v <;> try { simp [indexArgs] at h }
      rename_i needle
      simp only [indexArgs, Option.some.injEq] at h
      subst out
      rw [run_string_search text needle (by simp)]
      simp [searchResult, sindexOf]
      cases findPosition false text needle 0 <;> rfl

end JS.Shallow
