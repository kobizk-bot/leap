import JS.Shallow.Expr

/-!
# `Math` and integer conversions

`MathRealm s mo`: the object `mo` has the built-ins `Math.floor`, `Math.round`, `Math.sqrt`,
`Math.max`, `Math.min` and `Math.random` as its methods; the initial realm's global `Math` is such an object
(`mathRealm_initialState`). `MathEnv`: from the closure's environment, `Math` names it. The
expression lemmas for calls of these methods, and `pure_ofNum`, the checked conversion of a
Number to an integer (`toIntP`), which is stuck unless the Number is a safe integer.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-- The certified `Math` methods. -/
def mathNames : List String := ["floor", "round", "sqrt", "max", "min", "random"]

/-- The object `mo` has the certified `Math` methods. -/
def MathRealm (s : State) (mo : Loc) : Prop :=
  ∃ o, s.obj? mo = some o ∧ ∀ m ∈ mathNames, HasBuiltinMethod s o (ofString m) ("Math." ++ m)

/-- From the closure's environment `menv` of `s₀`, `Math` names `mo`, which in the realm has the
certified methods. -/
def MathEnv (s₀ : State) (menv : EnvLoc) (realm : State) (mo : Loc) : Prop :=
  lookupVar s₀ menv "Math" = some (.object mo) ∧ MathRealm realm mo

theorem MathRealm.kept {s s' : State} {mo : Loc} (h : MathRealm s mo) (hx : Kept s s') : MathRealm s' mo := by
  obtain ⟨o, ho, hm⟩ := h
  exact ⟨o, (hx.obj mo (lt_of_obj? ho)).trans ho, fun m hm' => (hm m hm').extend hx⟩

/-! ## The initial realm -/

/-- `MathRealm` of the global `Math`, as a Boolean. -/
def mathRealm? (s : State) : Bool :=
  match s.env? s.globalEnv with
  | some g => match g.vars.lookup "Math" with
    | some b => match b.value with
      | some (.object m) => objAt? s m fun mo => mathNames.all fun n => HasBuiltinMethod? s mo (ofString n) ("Math." ++ n)
      | _ => false
    | none => false
  | none => false

theorem mathRealm?_sound {s : State} (h : mathRealm? s = true) :
    ∃ g b mo, s.env? s.globalEnv = some g ∧ g.vars.lookup "Math" = some b ∧ b.value = some (.object mo) ∧
      MathRealm s mo := by
  unfold mathRealm? at h
  split at h <;> try cases h
  rename_i g hg
  split at h <;> try cases h
  rename_i b hb
  split at h <;> try cases h
  rename_i mo hv
  obtain ⟨o, ho, hall⟩ := objAt?_sound h
  refine ⟨g, b, mo, hg, hb, hv, o, ho, fun m hm => HasBuiltinMethod?_sound ?_⟩
  exact List.all_eq_true.1 hall m hm

theorem mathRealm_initialState :
    ∃ g b mo, initialState.env? initialState.globalEnv = some g ∧ g.vars.lookup "Math" = some b ∧
      b.value = some (.object mo) ∧ MathRealm initialState mo :=
  mathRealm?_sound (by decide +kernel)

/-! ## Name resolution of `Math` -/

theorem lookupBinding_envs_eq {s s' : State} (hk : ∀ e, e < s.envs.size → s'.env? e = s.env? e)
    {e : EnvLoc} (he : e < s.envs.size) (x : String) : lookupBinding s' e x = lookupBinding s e x := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    rw [lookupBinding_eq, lookupBinding_eq, hk e he]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i o _
            split
            · rename_i hlt; exact ih o hlt (by lomega)
            · rfl
          · rfl

/-- The value of a name resolves alike in a state that keeps the environment records. -/
theorem lookupValue_envs_eq {s s' : State} (hk : ∀ e, e < s.envs.size → s'.env? e = s.env? e)
    {e : EnvLoc} (he : e < s.envs.size) (x : String) : lookupValue s' e x = lookupValue s e x := by
  unfold lookupValue
  rw [lookupBinding_envs_eq hk he]
  split
  · rfl
  · rename_i l b hl
    have hlt : l < s.envs.size := by
      obtain ⟨r, hr, -⟩ := lookupBinding_record hl
      exact lt_of_env? hr
    rw [hk l hlt]
    split
    · rfl
    · split
      · rename_i t y _
        split
        · rename_i ht; rw [hk t (by lomega)]
        · rfl
      · rfl

/-- `MathEnv` holds in a state that keeps the environment records. -/
theorem MathEnv.keepsBut {s s' realm : State} {menv : EnvLoc} {mo : Loc} {owned : List Loc}
    (h : MathEnv s menv realm mo) (hk : KeepsBut s s' owned) (hm : menv < s.envs.size) :
    MathEnv s' menv realm mo := by
  refine ⟨?_, h.2⟩
  have h1 := h.1
  unfold lookupVar at h1 ⊢
  rw [lookupBinding_envs_eq hk.env hm]
  exact h1

section math

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- A certified `Math` method is the built-in object `f` of the realm in every represented state. -/
theorem MathEnv.method {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo) {m : String} (hm : m ∈ mathNames) :
    ∃ f fo, fo.kind = .builtin ("Math." ++ m) ∧ ∀ {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State},
      RepL Δ L (E :: es) scs s st → "Math" ∉ names scs → mathBuiltin st E m = some (mo, f) ∧ st.obj? f = some fo := by
  obtain ⟨hlook, o, ho, hmeth⟩ := hM
  obtain ⟨f, w, e, c, fo, hp, hf, hk⟩ := hmeth m hm
  refine ⟨f, fo, hk, fun {L E es s st} h hn => ?_⟩
  have hl : lookupVar st E "Math" = some (.object mo) := by
    unfold lookupVar at hlook ⊢
    rw [h.chain.lookupBinding_outer h.menv_lt_fenv hn (by decide),
      lookupBinding_envs_eq h.keeps.env h.menv]
    exact hlook
  have hko := h.realm.kept
  have ho' : st.obj? mo = some o := (hko.obj mo (lt_of_obj? ho)).trans ho
  have hf' : st.obj? f = some fo := (hko.obj f (lt_of_obj? hf)).trans hf
  have hgp : getPropP st mo (ofString m) = some (.object f) := by
    rw [getPropP, findPropertyP_own ho' hp]; rfl
  refine ⟨?_, hf'⟩
  unfold JS.Shallow.mathBuiltin
  rw [hl]; simp only; rw [hgp]; simp only; rw [hf']; simp only; rw [hk]; simp

theorem RepL.math {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State} {mo : Loc}
    (h : RepL Δ L (E :: es) scs s st) (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo) (hn : "Math" ∉ names scs)
    {m : String} (hm : m ∈ mathNames) : ∃ f, mathBuiltin st E m = some (mo, f) := by
  obtain ⟨f, fo, -, hall⟩ := hM.method (σ := σ) (scs := scs) hm
  exact ⟨f, (hall h hn).1⟩

/-- `Math.m(e)` for a method of one argument. -/
theorem pure_math1 {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo)
    (hn : "Math" ∉ names scs) (m : String) (hm : m ∈ mathNames) (g : Number → Number)
    (hg : ∀ x, mathP m [.number x] = some (.number (g x))) {e : Expr} {f : σ → Option Number}
    (he : SimPure Δ scs e f) :
    SimPure Δ scs (.call (.member (.ident "Math") m) [.expr e]) (fun s => (f s).bind fun a => some (g a)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨fl, hb⟩ := hr.math hM hn hm
  have ev := (he L E es s st a hr ha).1
  refine ⟨?_, trivial⟩
  unfold evalP
  simp only [hb, Option.bind_some, ev]
  exact hg a

/-- `Math.m(e₁, e₂)` for a method of two arguments. -/
theorem pure_math2 {mo : Loc} (hM : MathEnv Δ.s₀ Δ.menv Δ.realm mo)
    (hn : "Math" ∉ names scs) (m : String) (hm : m ∈ mathNames) (g : Number → Number → Number)
    (hg : ∀ x y, mathP m [.number x, .number y] = some (.number (g x y))) {e₁ e₂ : Expr}
    {f₁ f₂ : σ → Option Number} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.call (.member (.ident "Math") m) [.expr e₁, .expr e₂])
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (g a b)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb', rfl⟩ := hc
  obtain ⟨fl, hb⟩ := hr.math hM hn hm
  have ev₁ := (h₁ L E es s st a hr ha).1
  have ev₂ := (h₂ L E es s st b hr hb').1
  refine ⟨?_, trivial⟩
  unfold evalP
  simp only [hb, Option.bind_some, ev₁, ev₂]
  exact hg a b

theorem mathP_floor (x : Number) : mathP "floor" [.number x] = some (.number x.floor) := rfl
theorem mathP_round (x : Number) : mathP "round" [.number x] = some (.number x.round) := rfl
theorem mathP_sqrt (x : Number) : mathP "sqrt" [.number x] = some (.number (Number.sqrt x)) := rfl
theorem mathP_max (x y : Number) : mathP "max" [.number x, .number y] = some (.number (maxP x y)) := rfl
theorem mathP_min (x y : Number) : mathP "min" [.number x, .number y] = some (.number (minP x y)) := rfl

theorem lessThan_negInf_ofInt (a : Int) (ha : a.natAbs ≤ 2^53) : Number.lessThan .negInf (.ofInt a) = some true := by
  have hne : Number.negInf.bits ≠ (Number.ofInt a).bits := by
    intro h
    have := congrArg Number.toRat? ((Number.bits_eq_iff _ _).mp h)
    rw [Number.toRat?_negInf, Number.toRat?_ofInt a ha] at this
    cases this
  simp [Number.lessThan, Number.toRat?_ofInt a ha, hne]

/-- `Math.max` of safe integers is their maximum. -/
theorem maxP_ofInt (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    maxP (.ofInt a) (.ofInt b) = .ofInt (max a b) := by
  unfold maxP
  simp only [Number.isNaN_ofInt, Bool.false_eq_true, ↓reduceIte, lessThan_negInf_ofInt a ha, beq_self_eq_true,
    Number.lessThan_ofInt a b ha hb]
  by_cases h : a < b
  · simp [h, Int.max_eq_right (Int.le_of_lt h)]
  · rw [Int.max_eq_left (by omega)]
    simp only [h, decide_false, beq_iff_eq, Number.isZero_ofInt a ha, Number.isZero_ofInt b hb]
    by_cases hz : b = 0 ∧ a = 0
    · rw [hz.1, hz.2]; simp
    · have : ¬ (decide (b = 0) && decide (a = 0) && !(Number.ofInt b).isNegative) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
        exact fun h' => hz h'.1
      simp only [this, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]

/-! ## Numbers as integers -/

/-- A Number that is a safe integer, as the integer; `none` otherwise, including `-0`. -/
def toIntP (n : Number) : Option Int :=
  match n.toRat? with
  | some r => if r.den = 1 ∧ r.num.natAbs ≤ 2^53 ∧ Number.ofInt r.num = n then some r.num else none
  | none => none

theorem toIntP_spec {n : Number} {k : Int} (h : toIntP n = some k) : Number.ofInt k = n ∧ k.natAbs ≤ 2^53 := by
  unfold toIntP at h
  split at h
  · split at h
    · rename_i hc; cases h; exact ⟨hc.2.2, hc.2.1⟩
    · cases h
  · cases h

theorem toIntP_ofInt (k : Int) (hk : k.natAbs ≤ 2^53) : toIntP (Number.ofInt k) = some k := by
  unfold toIntP
  rw [Number.toRat?_ofInt k hk]
  simp [hk]

/-- `Math.floor(n / 2)` of a safe natural number `n`. -/
theorem toIntP_floor_half (n : Nat) (hn : n < 2^53) :
    toIntP (Number.floor (Number.div (Number.ofInt n) (Number.ofInt 2))) = some ((n : Int) / 2) := by
  have h := Number.floor_div_ofNat_two n hn
  simp only [Number.ofNat_eq_ofInt] at h
  rw [show ((2 : Nat) : Int) = 2 from rfl] at h
  rw [h, toIntP_ofInt _ (by omega)]
  simp

/-- A Number used as an integer, stuck unless it is a safe integer. -/
theorem pure_ofNum {e : Expr} {f : σ → Option Number} (h : SimPure Δ scs e f) :
    SimPure Δ scs e (fun s => (f s).bind toIntP) := by
  intro L E es s st k hr hk
  simp only [Option.bind_eq_some_iff] at hk
  obtain ⟨n, hn, hk⟩ := hk
  obtain ⟨h1, h2⟩ := toIntP_spec hk
  exact ⟨by rw [(h L E es s st n hr hn).1]; simp [Enc.enc, h1], h2⟩

end math

end JS.Shallow
