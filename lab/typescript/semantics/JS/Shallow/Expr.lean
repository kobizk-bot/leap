import JS.Shallow.Sim

/-!
# Expressions without effects

One lemma per construct of the pure expressions the translation emits: variable reads, literals,
the checked integer operators, Number arithmetic, comparisons, logical operators, array reads
and `length`. Each derives `SimPure` of an expression from that of its operands.
-/

namespace JS.Shallow

open JS.Logic
open JSString (ofString)

/-! ## Number facts -/

section numbers

theorem toInt32Int_ofInt {a : Int} (h1 : -2^31 ≤ a) (h2 : a < 2^31) : (Number.ofInt a).toInt32Int = a := by
  have hb : a.natAbs ≤ 2^53 := by omega
  simp only [Number.toInt32Int, Number.toUint32Nat, Number.toRat?_ofInt a hb]
  simp [Number.ratTrunc]
  split <;> omega

theorem toUint32Nat_ofInt_nat {c : Nat} (h : c < 2^32) : (Number.ofInt c).toUint32Nat = c :=
  Number.toUint32Nat_ofNat h

theorem toJSString_ofInt {k : Int} (h0 : 0 ≤ k) (h : k < 2^52) :
    (Number.ofInt k).toJSString = JSString.ofNat k.toNat := by
  have : Number.ofInt k = Number.ofNat k.toNat := by
    rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  rw [this, Number.toJSString_ofNat (by omega)]

end numbers

/-! ## Values -/

/-- A numeric shallow value: its encoding converts to a Number without running code. -/
class Numeric (α : Type) extends Enc α where
  toNum : α → Number
  toNumberP_enc : ∀ a, toNumberP (enc a) = some (toNum a)

instance : Numeric Number := { toNum := id, toNumberP_enc := fun _ => rfl }
instance : Numeric Int := { toNum := Number.ofInt, toNumberP_enc := fun _ => rfl }
instance : Numeric (Option Number) := { toNum := num, toNumberP_enc := fun a => by cases a <;> rfl }

section pure

variable {σ ν : Type} [VarNames ν] [Vars σ ν] {Δ : Fn ν} {scs : List (Scope ν)}

/-- Reading an initialized scalar variable. -/
theorem pure_var {α : Type} [Slotted α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → α) (hget : ∀ s, Vars.val s sl.var = Slotted.toS (get s)) :
    SimPure Δ scs (.ident (VarNames.name sl.var)) (fun s => some (get s)) := by
  intro L E es s st a h ha
  cases ha
  refine ⟨by simp only [evalP]; rw [h.read hsl hinit, hget, Slotted.enc_toS], ?_⟩
  exact (Slotted.ok_iff _).1 (hget s ▸ h.oks sl.var ⟨sl, hsl, rfl, hinit⟩)

/-- A literal integer. -/
theorem pure_int (k : Int) {n : Number} (hn : Number.ofInt k = n) (hk : k.natAbs ≤ 2^53) :
    SimPure Δ scs (.num n) (fun (_ : σ) => some k) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc, hn], hk⟩

/-- A negative integer literal `-n`. -/
theorem pure_int_neg (k : Int) {n : Number} (hn : Number.neg n = Number.ofInt k) (hk : k.natAbs ≤ 2^53) :
    SimPure Δ scs (.unary .neg (.num n)) (fun (_ : σ) => some k) := by
  intro L E es s st a h ha; cases ha
  exact ⟨by simp [evalP, unaryQ, toNumberP, Enc.enc, hn], hk⟩

/-- `null`, as a value of `number | null`. -/
theorem pure_null : SimPure Δ scs .null (fun (_ : σ) => some (none : Option Int)) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc], trivial⟩

/-- An integer as a value of `number | null`. -/
theorem pure_some {e : Expr} {f : σ → Option Int} (h : SimPure Δ scs e f) :
    SimPure Δ scs e (fun s => (f s).map some) := by
  intro L E es s st a hr ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact h L E es s st k hr hk

theorem pure_nullN : SimPure (α := NullNum) Δ scs .null (fun (_ : σ) => some none) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc], trivial⟩

/-- A Number as a value of `number | null`. -/
theorem pure_someN {e : Expr} {f : σ → Option Number} (h : SimPure Δ scs e f) :
    SimPure (α := NullNum) Δ scs e (fun s => (f s).map some) := by
  intro L E es s st a hr ha
  simp only at ha
  cases hk : f s with
  | none => rw [hk] at ha; cases ha
  | some k =>
    rw [hk] at ha; cases ha
    exact ⟨(h L E es s st k hr hk).1, trivial⟩

/-- `c ? t : e`. -/
theorem pure_cond {α : Type} [Enc α] {c t e : Expr} {fc : σ → Option Bool} {ft fe : σ → Option α}
    (hc : SimPure Δ scs c fc) (ht : SimPure Δ scs t ft) (he : SimPure Δ scs e fe) :
    SimPure Δ scs (.cond c t e) (fun s => (fc s).bind fun b => if b then ft s else fe s) := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff] at ha
  obtain ⟨b, hb, ha⟩ := ha
  have ec := (hc L E es s st b hr hb).1
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨ev, ok⟩ := he L E es s st a hr ha
    exact ⟨by simp [evalP, ec, Enc.enc, toBoolean, ev], ok⟩
  · simp only [↓reduceIte] at ha
    obtain ⟨ev, ok⟩ := ht L E es s st a hr ha
    exact ⟨by simp [evalP, ec, Enc.enc, toBoolean, ev], ok⟩

/-- A literal Number. -/
theorem pure_num (n : Number) : SimPure Δ scs (.num n) (fun (_ : σ) => some n) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc], trivial⟩

/-- A literal Boolean. -/
theorem pure_bool (b : Bool) : SimPure Δ scs (.bool b) (fun (_ : σ) => some b) := by
  intro L E es s st a h ha; cases ha; exact ⟨by simp [evalP, Enc.enc], trivial⟩

/-- An integer as a Number. -/
theorem pure_toNum {e : Expr} {f : σ → Option Int} (h : SimPure Δ scs e f) :
    SimPure Δ scs e (fun s => (f s).map Number.ofInt) := by
  intro L E es s st a hr ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨k, hk, rfl⟩ := ha
  exact ⟨(h L E es s st k hr hk).1, trivial⟩

/-- An array read used as a value of its element type: stuck at `undefined`. -/
theorem pure_defined {α : Type} [Prim α] {e : Expr} {f : σ → Option (Option α)} (h : SimPure Δ scs e f) :
    SimPure Δ scs e (fun s => (f s).bind id) := by
  intro L E es s st a hr ha
  simp only [Option.bind_eq_some_iff, id] at ha
  obtain ⟨r, hr', rfl⟩ := ha
  exact ⟨(h L E es s st _ hr hr').1, Prim.okay _⟩

section binary

variable {e₁ e₂ : Expr}

private theorem evalP_binary {st : State} {E : EnvLoc} {op : BinaryOp} (hop : op ≠ .instanceof ∧ op ≠ .in)
    {x y : Value} (h1 : evalP st E e₁ = some x) (h2 : evalP st E e₂ = some y) :
    evalP st E (.binary op e₁ e₂) = binaryQ op x y := by
  simp [evalP, hop.1, hop.2, h1, h2]

theorem pure_iadd {f₁ f₂ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.binary .add e₁ e₂) (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => iadd a b) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, b, hb, hc⟩ := hc
  obtain ⟨ea, oa⟩ := h₁ L E es s st a hr ha
  obtain ⟨eb, ob⟩ := h₂ L E es s st b hr hb
  simp only [iadd, safe] at hc; split at hc <;> cases hc
  rename_i hs
  refine ⟨?_, hs⟩
  rw [evalP_binary (by simp) ea eb]
  simp [binaryQ, Enc.enc, toNumberP, Number.add_ofInt a b oa ob hs]

theorem pure_isub {f₁ f₂ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.binary .sub e₁ e₂) (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => isub a b) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, b, hb, hc⟩ := hc
  obtain ⟨ea, oa⟩ := h₁ L E es s st a hr ha
  obtain ⟨eb, ob⟩ := h₂ L E es s st b hr hb
  simp only [isub, safe] at hc; split at hc <;> cases hc
  rename_i hs
  refine ⟨?_, hs⟩
  rw [evalP_binary (by simp) ea eb]
  simp [binaryQ, Enc.enc, toNumberP, Number.sub_ofInt a b oa ob hs]

theorem pure_imul {f₁ f₂ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.binary .mul e₁ e₂) (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => imul a b) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, b, hb, hc⟩ := hc
  obtain ⟨ea, oa⟩ := h₁ L E es s st a hr ha
  obtain ⟨eb, ob⟩ := h₂ L E es s st b hr hb
  simp only [imul, safe] at hc
  split at hc
  · cases hc
  · rename_i hz
    split at hc <;> cases hc
    rename_i hs
    refine ⟨?_, hs⟩
    rw [evalP_binary (by simp) ea eb]
    simp only [binaryQ, Enc.enc, toNumberP, Option.bind_some, Option.map_some, Option.some.injEq,
      Value.number.injEq]
    rw [Number.mul_ofInt a b oa ob hs]
    have hz' : ¬(a * b = 0 ∧ ¬(a < 0 ↔ b < 0)) := by simpa [decide_eq_decide] using hz
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, decide_eq_decide]
    simp [hz']

/-- `e >> 1`. -/
theorem pure_isar1 {f₁ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) {n : Number}
    (hn : Number.ofInt 1 = n) :
    SimPure Δ scs (.binary .sar e₁ (.num n)) (fun s => (f₁ s).bind isar1) := by
  intro L E es s st r hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  obtain ⟨ea, oa⟩ := h₁ L E es s st a hr ha
  simp only [isar1] at hc; split at hc <;> cases hc
  rename_i hb
  obtain ⟨h1, h2⟩ := hb
  refine ⟨?_, by show (a / 2).natAbs ≤ 2^53; omega⟩
  rw [evalP_binary (e₂ := .num n) (y := .number n) (by simp) ea (by simp [evalP])]
  subst hn
  simp only [binaryQ, Enc.enc, toNumberP, Option.bind_some, Option.map_some, Option.some.injEq,
    Value.number.injEq, Number.signedRightShift, toInt32Int_ofInt h1 h2,
    ]
  rfl

/-- `e >>> 1` on a nonnegative unsigned 32-bit integer. -/
theorem pure_iushr1 {f₁ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) {n : Number}
    (hn : Number.ofInt 1 = n) :
    SimPure Δ scs (.binary .shr e₁ (.num n)) (fun s => (f₁ s).bind iushr1) := by
  intro L E es s st r hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  obtain ⟨ea, oa⟩ := h₁ L E es s st a hr ha
  simp only [iushr1] at hc
  split at hc <;> cases hc
  rename_i hb
  obtain ⟨h0, hbound⟩ := hb
  refine ⟨?_, by show (a / 2).natAbs ≤ 2^53; omega⟩
  rw [evalP_binary (e₂ := .num n) (y := .number n) (by simp) ea (by simp [evalP])]
  subst hn
  have ha : Number.ofInt a = Number.ofNat a.toNat := by
    rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg h0]
  simp only [binaryQ, Enc.enc, toNumberP, Option.bind_some, Option.map_some, Option.some.injEq,
    Value.number.injEq, Number.unsignedRightShift, ha,
    Number.toUint32Nat_ofNat (show a.toNat < 2^32 by omega)]
  change Number.ofNat (a.toNat / 2) = Number.ofInt (a / 2)
  rw [Number.ofNat_eq_ofInt]
  congr 1
  omega

/-! ## Comparisons -/

private theorem two_ints {f₁ f₂ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂)
    {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State} (hr : RepL Δ L (E :: es) scs s st)
    {a b : Int} (ha : f₁ s = some a) (hb : f₂ s = some b) :
    evalP st E e₁ = some (.number (.ofInt a)) ∧ evalP st E e₂ = some (.number (.ofInt b)) ∧
      a.natAbs ≤ 2^53 ∧ b.natAbs ≤ 2^53 :=
  ⟨(h₁ L E es s st a hr ha).1, (h₂ L E es s st b hr hb).1, (h₁ L E es s st a hr ha).2,
    (h₂ L E es s st b hr hb).2⟩

/-- An integer comparison. -/
theorem pure_icmp {f₁ f₂ : σ → Option Int} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂)
    (op : BinaryOp) (r : Int → Int → Bool)
    (hop : ∀ a b : Int, a.natAbs ≤ 2^53 → b.natAbs ≤ 2^53 →
      binaryQ op (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (r a b)))
    (hop' : op ≠ .instanceof ∧ op ≠ .in) :
    SimPure Δ scs (.binary op e₁ e₂) (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (r a b)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  obtain ⟨ea, eb, oa, ob⟩ := two_ints h₁ h₂ hr ha hb
  exact ⟨by rw [evalP_binary hop' ea eb, hop a b oa ob]; rfl, trivial⟩

theorem binaryQ_lt_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .lt (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a < b))) := by
  simp [binaryQ, toNumberP, Number.lessThan_ofInt a b ha hb]

theorem binaryQ_gt_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .gt (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (b < a))) := by
  simp [binaryQ, toNumberP, Number.lessThan_ofInt b a hb ha]

theorem binaryQ_le_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .le (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a ≤ b))) := by
  simp [binaryQ, toNumberP, Number.lessThan_ofInt b a hb ha]
  by_cases h : a ≤ b <;> simp [h] <;> omega

theorem binaryQ_ge_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .ge (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (b ≤ a))) := by
  simp [binaryQ, toNumberP, Number.lessThan_ofInt a b ha hb]
  by_cases h : b ≤ a <;> simp [h] <;> omega

theorem binaryQ_eq_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .strictEq (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a = b))) := by
  simp [binaryQ, isStrictlyEqual, Number.equal_ofInt a b ha hb]

theorem binaryQ_ne_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .strictNe (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a ≠ b))) := by
  simp [binaryQ, isStrictlyEqual, Number.equal_ofInt a b ha hb]

theorem binaryQ_looseEq_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .looseEq (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a = b))) := by
  simp [binaryQ, Number.equal_ofInt a b ha hb]

theorem binaryQ_looseNe_int (a b : Int) (ha : a.natAbs ≤ 2^53) (hb : b.natAbs ≤ 2^53) :
    binaryQ .looseNe (.number (.ofInt a)) (.number (.ofInt b)) = some (.bool (decide (a ≠ b))) := by
  simp [binaryQ, Number.equal_ofInt a b ha hb]

/-- A comparison of numeric values, as Numbers. -/
theorem pure_ncmp {α β : Type} [Numeric α] [Numeric β] {f₁ : σ → Option α} {f₂ : σ → Option β}
    (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) (op : BinaryOp) (r : Number → Number → Bool)
    (hop : ∀ x y : Value, ∀ a b : Number, toNumberP x = some a → toNumberP y = some b →
      binaryQ op x y = some (.bool (r a b)))
    (hop' : op ≠ .instanceof ∧ op ≠ .in) :
    SimPure Δ scs (.binary op e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (r (Numeric.toNum a) (Numeric.toNum b))) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  exact ⟨by rw [evalP_binary hop' ea eb, hop _ _ _ _ (Numeric.toNumberP_enc a) (Numeric.toNumberP_enc b)]; rfl,
    trivial⟩

theorem binaryQ_lt (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .lt x y = some (.bool (lt a b)) := by simp [binaryQ, ha, hb, lt]
theorem binaryQ_gt (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .gt x y = some (.bool (gt a b)) := by simp [binaryQ, ha, hb, gt]
theorem binaryQ_le (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .le x y = some (.bool (le a b)) := by simp [binaryQ, ha, hb, le]
theorem binaryQ_ge (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .ge x y = some (.bool (ge a b)) := by simp [binaryQ, ha, hb, ge]

/-- `===` and `!==` between Numbers. -/
theorem pure_neq {f₁ f₂ : σ → Option Number} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂)
    (neg : Bool) :
    SimPure Δ scs (.binary (if neg then .strictNe else .strictEq) e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (eq a b != neg)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  refine ⟨?_, trivial⟩
  cases neg <;> simp [evalP, ea, eb, binaryQ, isStrictlyEqual, Enc.enc, eq]

/-- `===` and `!==` between an array read and a Number. -/
theorem pure_ueq {f₁ : σ → Option (Option Number)} {f₂ : σ → Option Number} (h₁ : SimPure Δ scs e₁ f₁)
    (h₂ : SimPure Δ scs e₂ f₂) (neg : Bool) :
    SimPure Δ scs (.binary (if neg then .strictNe else .strictEq) e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (eqU a b != neg)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  refine ⟨?_, trivial⟩
  cases a <;> cases neg <;> simp [evalP, ea, eb, binaryQ, isStrictlyEqual, Enc.enc, eqU]

/-- `==` and `!=` between an array read and a Number: `undefined` is loosely equal to no Number. -/
theorem pure_looseU {f₁ : σ → Option (Option Number)} {f₂ : σ → Option Number} (h₁ : SimPure Δ scs e₁ f₁)
    (h₂ : SimPure Δ scs e₂ f₂) (neg : Bool) :
    SimPure Δ scs (.binary (if neg then .looseNe else .looseEq) e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (eqU a b != neg)) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  refine ⟨?_, trivial⟩
  cases a <;> cases neg <;> simp [evalP, ea, eb, binaryQ, Enc.enc, eqU]

/-! ## Number arithmetic -/

/-- A Number operator on numeric operands. -/
theorem pure_narith {α β : Type} [Numeric α] [Numeric β] {f₁ : σ → Option α} {f₂ : σ → Option β}
    (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) (op : BinaryOp) (g : Number → Number → Number)
    (hop : ∀ x y : Value, ∀ a b : Number, toNumberP x = some a → toNumberP y = some b →
      binaryQ op x y = some (.number (g a b)))
    (hop' : op ≠ .instanceof ∧ op ≠ .in) :
    SimPure Δ scs (.binary op e₁ e₂)
      (fun s => (f₁ s).bind fun a => (f₂ s).bind fun b => some (g (Numeric.toNum a) (Numeric.toNum b))) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  have eb := (h₂ L E es s st b hr hb).1
  exact ⟨by rw [evalP_binary hop' ea eb, hop _ _ _ _ (Numeric.toNumberP_enc a) (Numeric.toNumberP_enc b)]; rfl,
    trivial⟩

theorem binaryQ_add (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .add x y = some (.number (Number.add a b)) := by
  cases x <;> cases y <;> simp_all [binaryQ, toNumberP]
theorem binaryQ_sub (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .sub x y = some (.number (Number.sub a b)) := by simp [binaryQ, ha, hb]
theorem binaryQ_mul (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .mul x y = some (.number (Number.mul a b)) := by simp [binaryQ, ha, hb]
theorem binaryQ_div (x y : Value) (a b : Number) (ha : toNumberP x = some a) (hb : toNumberP y = some b) :
    binaryQ .div x y = some (.number (Number.div a b)) := by simp [binaryQ, ha, hb]

/-! ## Logical operators -/

theorem pure_and {f₁ f₂ : σ → Option Bool} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.logical .and e₁ e₂) (fun s => (f₁ s).bind fun a => if a then f₂ s else some false) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  refine ⟨?_, trivial⟩
  cases a
  · cases hc; simp [evalP, ea, Enc.enc, toBoolean]
  · simp only [↓reduceIte] at hc
    simp [evalP, ea, Enc.enc, toBoolean, (h₂ L E es s st c hr hc).1]

theorem pure_or {f₁ f₂ : σ → Option Bool} (h₁ : SimPure Δ scs e₁ f₁) (h₂ : SimPure Δ scs e₂ f₂) :
    SimPure Δ scs (.logical .or e₁ e₂) (fun s => (f₁ s).bind fun a => if a then some true else f₂ s) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨a, ha, hc⟩ := hc
  have ea := (h₁ L E es s st a hr ha).1
  refine ⟨?_, trivial⟩
  cases a
  · simp only [Bool.false_eq_true, ↓reduceIte] at hc
    simp [evalP, ea, Enc.enc, toBoolean, (h₂ L E es s st c hr hc).1]
  · cases hc; simp [evalP, ea, Enc.enc, toBoolean]

theorem pure_not {e : Expr} {f : σ → Option Bool} (h : SimPure Δ scs e f) :
    SimPure Δ scs (.unary .not e) (fun s => (f s).map (!·)) := by
  intro L E es s st c hr hc
  simp only [Option.map_eq_some_iff] at hc
  obtain ⟨a, ha, rfl⟩ := hc
  refine ⟨?_, trivial⟩
  simp [evalP, (h L E es s st a hr ha).1, unaryQ, Enc.enc, toBoolean]

/-! ## Arrays -/

theorem findPropertyP_beyond {st : State} {l : Loc} {vals : List Value} (hw : World st)
    (h : DenseArray st l vals) {i : Nat} (hi : vals.length ≤ i) (hi' : i < 2^32 - 1) :
    findPropertyP st l (.ofNat i) = some none := by
  rw [findPropertyP_proto h (arrayPrefix_ownProperty_beyond (h.length_le hw) hi hi') rfl rfl (h.proto_lt hw)]
  exact findPropertyP_arrayPrototype_index hw hi'

/-- An array variable resolves to its location. -/
theorem RepL.read_obj {L : ν → Loc} {E : EnvLoc} {es : List EnvLoc} {s : σ} {st : State}
    (hr : RepL Δ L (E :: es) scs s st) {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    {v : SVal} (hv : Vars.val s sl.var = v) (ho : v.isObj = true) :
    lookupVar st E (VarNames.name sl.var) = some (.object (L sl.var)) := by
  rw [hr.read hsl hinit, hv, SVal.enc_obj ho]

/-- `a[k]` of an array variable at an integer key below `2^32 - 1`. -/
theorem pure_index {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc)) {e : Expr}
    {f : σ → Option Int} (hk : SimPure Δ scs e f) :
    SimPure Δ scs (.index (.ident (VarNames.name sl.var)) e) (fun s => (f s).bind fun k => read (get s) k) := by
  intro L E es s st c hr hc
  simp only [Option.bind_eq_some_iff] at hc
  obtain ⟨k, hkv, hc⟩ := hc
  obtain ⟨ek, ok⟩ := hk L E es s st k hr hkv
  simp only [read] at hc; split at hc <;> cases hc
  rename_i hb
  refine ⟨?_, trivial⟩
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  have hkey : Number.ofInt k = Number.ofNat k.toNat := by rw [Number.ofNat_eq_ofInt, Int.toNat_of_nonneg hb.1]
  simp only [evalP, hl, Option.bind_some, ek, Enc.enc, hkey]
  by_cases hin : 0 ≤ k ∧ k.toNat < (get s).size
  · simp only [idx, hin, and_self, ↓reduceDIte]
    rw [hd.getMemberP_index (by simpa using hsize) (by simpa using hin.2)]
    simp
  · simp only [idx, hin, ↓reduceDIte]
    have hge : (get s).size ≤ k.toNat := by omega
    simp only [getMemberP, propertyKeyP, Option.bind_some, Number.toJSString_ofNat (show k.toNat < 2^52 by omega)]
    rw [getPropP, show PropertyKey.string (JSString.ofNat k.toNat) = .ofNat k.toNat from rfl,
      findPropertyP_beyond hr.world hd (by simpa using hge) (by omega)]
    rfl

/-- `a.length` of an array variable. -/
theorem pure_length {α : Type} [Prim α] {sl : Slot ν} (hsl : sl ∈ scs.flatten) (hinit : sl.init = true)
    (get : σ → Array α) (hget : ∀ s, Vars.val s sl.var = .arr ((get s).toList.map Enc.enc)) :
    SimPure Δ scs (.member (.ident (VarNames.name sl.var)) "length") (fun s => some (len (get s))) := by
  intro L E es s st c hr hc
  cases hc
  have hl := hr.read_obj hsl hinit (hget s) rfl
  have hd : DenseArray st (L sl.var) ((get s).toList.map Enc.enc) := hr.holds ⟨sl, hsl, rfl, hinit⟩ (hget s) rfl
  have hsize := hd.length_le hr.world
  simp only [List.length_map, Array.length_toList] at hsize
  refine ⟨?_, by show ((get s).size : Int).natAbs ≤ 2^53; omega⟩
  simp only [evalP, hl, Option.bind_some, hd.getMemberP_length, Enc.enc, len, List.length_map,
    Array.length_toList]
  rfl

end binary

end pure

end JS.Shallow
