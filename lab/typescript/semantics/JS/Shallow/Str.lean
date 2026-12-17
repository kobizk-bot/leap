import JS.Shallow.Alloc

/-!
# Strings

Strings are primitive values: a shallow string is its `JSString` of UTF-16 code units. The pure
lemmas cover concatenation, strict equality, `length` (a safe integer) and indexing (a single
code unit); the string methods `slice`, `startsWith`, `includes` and `indexOf` and template
literals with string and number substitutions are expressions with effects whose evaluation
keeps the state.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)
open Builtins.String

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

section pure

variable {e₁ e₂ : Expr}

/-- A string literal. -/
theorem pure_str (t : JSString) : SimPure Δ scs (.str t) (fun (_ : σ) => some t) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc], trivial⟩

/-- `a + b` on strings. -/
theorem pure_sconcat {f₁ f₂ : σ → Option JSString} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.binary .add e₁ e₂) (fun s => (f₁ s).bind fun a => (f₂ s).map fun b => a ++ b) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  exact ⟨by simp [evalP, ea, eb, binaryQ, Enc.enc], trivial⟩

/-- `===` and `!==` between strings. -/
theorem pure_seq {f₁ f₂ : σ → Option JSString} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂)
    (neg : Bool) :
    SimPure Δ scs (.binary (if neg then .strictNe else .strictEq) e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (decide (a = b) != neg)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  refine ⟨?_, trivial⟩
  cases neg <;> simp [evalP, ea, eb, binaryQ, isStrictlyEqual, Enc.enc] <;> cases h : decide (a = b) <;> simp_all

/-- `t.length` of a string, a safe integer. -/
@[inline] def slen (t : JSString) : Option Int := if t.length ≤ 2^53 then some t.length else none

theorem pure_slength {e : Expr} {f : σ → Option JSString} (h : SimPure Δ scs e f) :
    SimPure Δ scs (.member e "length") (fun s => (f s).bind slen) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, slen] at hc
  obtain ⟨t, ht, hc⟩ := hc
  split at hc <;> cases hc
  rename_i hb
  have et := (h L E es s st t hr ht).1
  refine ⟨?_, by show ((t.length : Int)).natAbs ≤ 2^53; omega⟩
  simp only [evalP, et, Enc.enc, Option.bind_some, getMemberP_string_length, Number.ofNat_eq_ofInt]

/-- `t[k]` of a string: its code unit at `k`, stuck outside the string. -/
@[inline] def sidx (t : JSString) (k : Int) : Option JSString :=
  if 0 ≤ k ∧ k < t.length ∧ t.length ≤ 2^32 - 1 then some ⟨[t.units[k.toNat]!]⟩ else none

theorem pure_sindex {e ke : Expr} {f : σ → Option JSString} {fk : σ → Option Int} (h : SimPure Δ scs e f)
    (hk : SimPure Δ scs ke fk) :
    SimPure Δ scs (.index e ke) (fun s => (f s).bind fun t => (fk s).bind fun k => sidx t k) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, sidx] at hc
  obtain ⟨t, ht, k, hkv, hc⟩ := hc
  split at hc <;> cases hc
  rename_i hb
  obtain ⟨h0, hlt, hs⟩ := hb
  have et := (h L E es s st t hr ht).1
  have ek := (hk L E es s st k hr hkv).1
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  have hi : k.toNat < t.length := by omega
  refine ⟨?_, trivial⟩
  simp only [evalP, et, ek, Enc.enc, Option.bind_some, hkey, getMemberP_string_index st t hs hi]
  simp [getElem!_pos t.units k.toNat (by simpa [JSString.length] using hi)]

end pure

/-! ## String methods -/

section methods

/-- An expression that keeps the state, with the shallow value `a`. -/
theorem simE_keep {α : Type} [Enc α] {e : Expr} {f : σ → Option α}
    (h : ∀ L E es s st a, RepL Δ L (E :: es) scs s st → f s = some a →
      Total (evalExpr · E e) ⟨fun v st' => v = Enc.enc a ∧ Enc.ok a ∧ st' = st, fun _ _ => False⟩ st) :
    SimE Δ scs e (fun s => (f s).map fun a => (a, s)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨a', ha, rfl, rfl⟩ := hm
  exact Total.mono (h L E es s st a' hr ha) (fun v st' ⟨h1, h2, h3⟩ => ⟨h1, h2, h3 ▸ hr⟩) (fun _ _ h => h)

/-- `t.slice(i, j)` of a string. -/
theorem simE_sslice2 {e ie je : Expr} {f : σ → Option JSString} {fi fj : σ → Option Int}
    (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hi : SimPure Δ scs ie fi) (hpi : pureSyntax ie = true)
    (hj : SimPure Δ scs je fj) (hpj : pureSyntax je = true) :
    SimE Δ scs (.call (.member e "slice") [.expr ie, .expr je])
      (fun s => ((f s).bind fun t => (fi s).bind fun i => (fj s).map fun j =>
        sliceString t (.ofInt i) (.ofInt j)).map fun a => (a, s)) := by
  refine simE_keep fun L E es s st a hr ha => ?_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨t, ht, i, hiv, j, hjv, rfl⟩ := ha
  have et := (h L E es s st t hr ht).1
  have ei := (hi L E es s st i hr hiv).1
  have ej := (hj L E es s st j hr hjv).1
  exact evalExpr_string_builtin hr.world (by decide) rfl findBuiltin_string_slice
    (by rw [evalPure_eq_evalP e hp]; exact et)
    (by simp [evalPureArgs, evalPure_eq_evalP ie hpi, evalPure_eq_evalP je hpj, ei, ej, Enc.enc])
    (fun _ => run_string_slice t _ _) ⟨rfl, trivial, rfl⟩

/-- `t.slice(i)` of a string. -/
theorem simE_sslice1 {e ie : Expr} {f : σ → Option JSString} {fi : σ → Option Int}
    (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hi : SimPure Δ scs ie fi) (hpi : pureSyntax ie = true) :
    SimE Δ scs (.call (.member e "slice") [.expr ie])
      (fun s => ((f s).bind fun t => (fi s).bind fun i =>
        if t.length ≤ 2^53 then some (sliceString t (.ofInt i) (.ofNat t.length)) else none).map fun a => (a, s)) := by
  refine simE_keep fun L E es s st a hr ha => ?_
  simp only [Option.bind_eq_some_iff] at ha
  obtain ⟨t, ht, i, hiv, ha⟩ := ha
  split at ha <;> cases ha
  rename_i hs
  have et := (h L E es s st t hr ht).1
  have ei := (hi L E es s st i hr hiv).1
  exact evalExpr_string_builtin hr.world (by decide) rfl findBuiltin_string_slice
    (by rw [evalPure_eq_evalP e hp]; exact et)
    (by simp [evalPureArgs, evalPure_eq_evalP ie hpi, ei, Enc.enc])
    (fun _ => run_string_slice_default t _ hs) ⟨rfl, trivial, rfl⟩

/-- `t.startsWith(n)`. -/
theorem simE_startsWith {e ne : Expr} {f fn : σ → Option JSString}
    (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hn : SimPure Δ scs ne fn) (hpn : pureSyntax ne = true) :
    SimE Δ scs (.call (.member e "startsWith") [.expr ne])
      (fun s => ((f s).bind fun t => (fn s).map fun n => matchesAt t n 0).map fun a => (a, s)) := by
  refine simE_keep fun L E es s st a hr ha => ?_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨t, ht, n, hnv, rfl⟩ := ha
  have et := (h L E es s st t hr ht).1
  have en := (hn L E es s st n hr hnv).1
  exact evalExpr_string_builtin hr.world (by decide) rfl (findBuiltin_string_search (.inl rfl))
    (by rw [evalPure_eq_evalP e hp]; exact et)
    (by simp [evalPureArgs, evalPure_eq_evalP ne hpn, en, Enc.enc])
    (fun _ => run_string_search t n (.inl rfl)) ⟨by simp [searchResult, Enc.enc], trivial, rfl⟩

/-- `t.includes(n)`. -/
theorem simE_includes {e ne : Expr} {f fn : σ → Option JSString}
    (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hn : SimPure Δ scs ne fn) (hpn : pureSyntax ne = true) :
    SimE Δ scs (.call (.member e "includes") [.expr ne])
      (fun s => ((f s).bind fun t => (fn s).map fun n => (findPosition false t n 0).isSome).map fun a => (a, s)) := by
  refine simE_keep fun L E es s st a hr ha => ?_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨t, ht, n, hnv, rfl⟩ := ha
  have et := (h L E es s st t hr ht).1
  have en := (hn L E es s st n hr hnv).1
  exact evalExpr_string_builtin hr.world (by decide) rfl (findBuiltin_string_search (.inr (.inl rfl)))
    (by rw [evalPure_eq_evalP e hp]; exact et)
    (by simp [evalPureArgs, evalPure_eq_evalP ne hpn, en, Enc.enc])
    (fun _ => run_string_search t n (.inr (.inl rfl))) ⟨by simp [searchResult, Enc.enc], trivial, rfl⟩

/-- `t.indexOf(n)`: the first position of `n`, or `-1`. -/
def sindexOf (t n : JSString) : Number :=
  match findPosition false t n 0 with
  | some i => .ofNat i
  | none => .ofInt (-1)

theorem simE_indexOf {e ne : Expr} {f fn : σ → Option JSString}
    (h : SimPure Δ scs e f) (hp : pureSyntax e = true) (hn : SimPure Δ scs ne fn) (hpn : pureSyntax ne = true) :
    SimE Δ scs (.call (.member e "indexOf") [.expr ne])
      (fun s => ((f s).bind fun t => (fn s).map fun n => sindexOf t n).map fun a => (a, s)) := by
  refine simE_keep fun L E es s st a hr ha => ?_
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ha
  obtain ⟨t, ht, n, hnv, rfl⟩ := ha
  have et := (h L E es s st t hr ht).1
  have en := (hn L E es s st n hr hnv).1
  exact evalExpr_string_builtin hr.world (by decide) rfl (findBuiltin_string_search (.inr (.inr rfl)))
    (by rw [evalPure_eq_evalP e hp]; exact et)
    (by simp [evalPureArgs, evalPure_eq_evalP ne hpn, en, Enc.enc])
    (fun _ => run_string_search t n (.inr (.inr rfl)))
    ⟨by simp only [searchResult, sindexOf, Enc.enc]; simp; cases findPosition false t n 0 <;> rfl, trivial, rfl⟩

end methods

/-! ## Template literals -/

section templates

/-- A primitive's string, as a template substitution converts it. -/
def toStr? : Value → Option JSString
  | .string t => some t
  | .number n => some n.toJSString
  | _ => none

theorem run_toJSString_of {v : Value} {t : JSString} {call : CallFn} {st : State} (h : toStr? v = some t) :
    run (toJSString call v) st = (.ok t, st) := by
  cases v <;> simp_all [toStr?, toJSString, primitiveToString]

/-- The substitutions of a template, without effects, as strings. -/
def SimStrs (Δ : Fn ν) (scs : List (Scope ν)) (exprs : List Expr) (f : σ → Option (List JSString)) : Prop :=
  ∀ L E es s st ts, RepL Δ L (E :: es) scs s st → f s = some ts →
    ∃ vs : List Value, exprs.map (evalP st E) = vs.map some ∧ vs.map toStr? = ts.map some

theorem strs_nil : SimStrs (σ := σ) Δ scs [] (fun _ => some []) := by
  intro L E es s st ts hr ht; cases ht; exact ⟨[], rfl, rfl⟩

theorem strs_str {e : Expr} {fe : σ → Option JSString} {rest : List Expr} {fr : σ → Option (List JSString)}
    (he : SimPure Δ scs e fe) (hr : SimStrs Δ scs rest fr) :
    SimStrs Δ scs (e :: rest) (fun s => (fe s).bind fun t => (fr s).map (t :: ·)) := by
  intro L E es s st ts hrep ht
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
  obtain ⟨t, htv, ts', hts, rfl⟩ := ht
  obtain ⟨vs, h1, h2⟩ := hr L E es s st ts' hrep hts
  exact ⟨.string t :: vs, by simp [(he L E es s st t hrep htv).1, h1, Enc.enc], by simp [toStr?, h2]⟩

theorem strs_num {α : Type} [Numeric α] (hnum : ∀ n : α, Enc.enc n = .number (Numeric.toNum n)) {e : Expr}
    {fe : σ → Option α} {rest : List Expr}
    {fr : σ → Option (List JSString)} (he : SimPure Δ scs e fe) (hr : SimStrs Δ scs rest fr) :
    SimStrs Δ scs (e :: rest) (fun s => (fe s).bind fun n => (fr s).map ((Numeric.toNum n).toJSString :: ·)) := by
  intro L E es s st ts hrep ht
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
  obtain ⟨n, hnv, ts', hts, rfl⟩ := ht
  obtain ⟨vs, h1, h2⟩ := hr L E es s st ts' hrep hts
  have hv := hnum n
  exact ⟨.number (Numeric.toNum n) :: vs, by simp [(he L E es s st n hrep hnv).1, h1, hv], by simp [toStr?, h2]⟩

/-- A template's string from its first segment, substitutions and following segments. -/
def tmpl : JSString → List (JSString × JSString) → JSString
  | acc, [] => acc
  | acc, (p, t) :: rest => tmpl (acc ++ p ++ t) rest

theorem total_templateParts {st : State} {E : EnvLoc} {Q : Post JSString} :
    ∀ (subs : List Expr) (texts : List JSString) (vs : List Value) (ts : List JSString) (acc : JSString),
      subs.map (evalP st E) = vs.map some → vs.map toStr? = ts.map some → subs.length = texts.length →
      Q.ok (tmpl acc (ts.zip texts)) st → Total (fun k => templateParts k E acc (subs.zip texts)) Q st
  | [], texts, vs, ts, acc, h1, h2, hl, hq => by
    cases vs with
    | nil => cases ts with
      | nil => exact templateParts_nil (by simpa [tmpl] using hq)
      | cons => simp at h2
    | cons => simp at h1
  | e :: subs, [], _, _, _, _, _, hl, _ => by simp at hl
  | e :: subs, t :: texts, vs, ts, acc, h1, h2, hl, hq => by
    cases vs with
    | nil => simp at h1
    | cons v vs => cases ts with
      | nil => simp at h2
      | cons p ts =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        simp only [List.zip_cons_cons]
        refine templateParts_cons (Total.of_converges (evalP_converges e h1.1) ⟨p, fun _ => run_toJSString_of h2.1, ?_⟩)
        exact total_templateParts subs texts vs ts _ h1.2 h2.2 (by simpa using hl) (by simpa [tmpl] using hq)

/-- A template literal whose substitutions are strings and numbers without effects. -/
theorem simE_template {texts : List JSString} {subs : List Expr} {f : σ → Option (List JSString)}
    (h : SimStrs Δ scs subs f) (hl : subs.length = texts.tail.length) :
    SimE Δ scs (.template texts subs)
      (fun s => (f s).map fun ts => (tmpl (texts.headD default) (ts.zip texts.tail), s)) := by
  intro L E es s st a s' hr hm
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
  obtain ⟨ts, hts, rfl, rfl⟩ := hm
  obtain ⟨vs, h1, h2⟩ := h L E es s st ts hr hts
  exact evalExpr_template (total_templateParts subs texts.tail vs ts _ h1 h2 hl ⟨rfl, trivial, hr⟩)

end templates

end JS.Shallow
