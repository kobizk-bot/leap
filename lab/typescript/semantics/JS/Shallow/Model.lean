import JS.Number

/-!
# Shallow models

The Lean side of the compositional TypeScript translation. A function's model runs over an
explicit state, a structure with one field per mutable local, parameter and owned array of the
function, in the monad `SM σ ρ` of state transformers with explicit completions: a statement
completes normally, breaks or continues (with an optional label), returns a value of type `ρ`,
or is stuck. A stuck model is one whose run leaves the fragment the translation models: an
integer result beyond `2^53`, an array write outside the array, or a loop iteration or recursive
call that does not decrease its measure. Stuckness is the only partiality, so termination,
integer exactness and bounds are separate obligations about the model rather than conditions of
having one.

Integer-valued locals are `Int`, kept exact by the checked operations `iadd`, `isub`, `imul`,
`isar1` and `ihalf`. Array reads give `Option Number`, `none` for a read outside the array, which
JavaScript's `undefined` is; `num` reads it as a Number the way arithmetic and comparisons do.

Loops are `whileLoop` and `forLoop`, recursive over the whole state with a measure: an
iteration whose measure does not decrease is stuck.
-/

namespace JS.Shallow

/-- The outcome of a shallow computation. -/
inductive Res (σ ρ α : Type) where
  | ok (a : α) (s : σ)
  | brk (label : Option String) (s : σ)
  | cont (label : Option String) (s : σ)
  | ret (r : ρ) (s : σ)
  | stuck

/-- Shallow computations over the state `σ` in a function returning `ρ`. -/
def SM (σ ρ α : Type) : Type := σ → Res σ ρ α

namespace SM

variable {σ ρ α β : Type}

@[inline] protected def pure (a : α) : SM σ ρ α := fun s => .ok a s

@[inline] protected def bind (m : SM σ ρ α) (f : α → SM σ ρ β) : SM σ ρ β := fun s =>
  match m s with
  | .ok a s' => f a s'
  | .brk l s' => .brk l s'
  | .cont l s' => .cont l s'
  | .ret r s' => .ret r s'
  | .stuck => .stuck

instance : Monad (SM σ ρ) where
  pure := SM.pure
  bind := SM.bind

/-- An expression of the state, stuck where it is `none`. -/
@[inline] def lift (f : σ → Option α) : SM σ ρ α := fun s =>
  match f s with
  | some a => .ok a s
  | none => .stuck

/-- A statement that changes the state, stuck where it is `none`. -/
@[inline] def step (f : σ → Option σ) : SM σ ρ Unit := fun s =>
  match f s with
  | some s' => .ok () s'
  | none => .stuck

/-- The empty statement. -/
@[inline] def skip : SM σ ρ Unit := fun s => .ok () s

/-- A statement that leaves the modelled fragment: `throw`. -/
@[inline] def stuck : SM σ ρ α := fun _ => .stuck

/-- `if (c) t else e`. -/
@[inline] def ite (c : SM σ ρ Bool) (t e : SM σ ρ Unit) : SM σ ρ Unit :=
  SM.bind c fun b => if b then t else e

/-- Statements in sequence. -/
@[inline] def seq (m k : SM σ ρ Unit) : SM σ ρ Unit := SM.bind m fun _ => k

/-- `return e`. -/
@[inline] def ret (f : σ → Option ρ) : SM σ ρ Unit := fun s =>
  match f s with
  | some r => .ret r s
  | none => .stuck

/-- `return e` for an expression `e` whose evaluation changes the state. -/
def retWith (m : σ → Option (ρ × σ)) : SM σ ρ Unit := fun s =>
  match m s with
  | some (r, s') => .ret r s'
  | none => .stuck

/-- `break` with an optional label. -/
@[inline] def brk (l : Option String) : SM σ ρ Unit := fun s => .brk l s

/-- `continue` with an optional label. -/
@[inline] def cont (l : Option String) : SM σ ρ Unit := fun s => .cont l s

/-- Whether `continue` with label `l` continues a loop with the labels `labels`. -/
def continues (labels : List String) : Option String → Bool
  | none => true
  | some l => labels.contains l

/-- The outcome of a loop body: the next iteration from the state `s'` unless the body exits the
loop. -/
@[inline] def afterBody (labels : List String) (next : σ → Res σ ρ Unit) : Res σ ρ Unit → Res σ ρ Unit
  | .ok () s' => next s'
  | .cont l s' => if continues labels l then next s' else .cont l s'
  | .brk none s' => .ok () s'
  | .brk (some l) s' => .brk (some l) s'
  | .ret r s' => .ret r s'
  | .stuck => .stuck

/-- `while (c) b` with the measure `μ`: an iteration that does not decrease it is stuck. -/
def whileLoop (labels : List String) (μ : σ → Nat) (c : SM σ ρ Bool) (b : SM σ ρ Unit) :
    SM σ ρ Unit := fun s =>
  match c s with
  | .ok true s₁ => afterBody labels (fun s₂ =>
      if μ s₂ < μ s then whileLoop labels μ c b s₂ else .stuck) (b s₁)
  | .ok false s₁ => .ok () s₁
  | .brk l s₁ => .brk l s₁
  | .cont l s₁ => .cont l s₁
  | .ret r s₁ => .ret r s₁
  | .stuck => .stuck
termination_by s => μ s

/-- `for (; c; u) b` with the measure `μ`, compared between the state before the test and the
state after the update. -/
def forLoop (labels : List String) (μ : σ → Nat) (c : SM σ ρ Bool) (u b : SM σ ρ Unit) :
    SM σ ρ Unit := fun s =>
  match c s with
  | .ok true s₁ => afterBody labels (fun s₂ =>
      match u s₂ with
      | .ok () s₃ => if μ s₃ < μ s then forLoop labels μ c u b s₃ else .stuck
      | .brk l s₃ => .brk l s₃
      | .cont l s₃ => .cont l s₃
      | .ret r s₃ => .ret r s₃
      | .stuck => .stuck) (b s₁)
  | .ok false s₁ => .ok () s₁
  | .brk l s₁ => .brk l s₁
  | .cont l s₁ => .cont l s₁
  | .ret r s₁ => .ret r s₁
  | .stuck => .stuck
termination_by s => μ s

/-- Whether the state of an outcome has the array `a`. -/
def keepsArr {α : Type} [DecidableEq α] (get : σ → Array α) (a : Array α) : Res σ ρ Unit → Bool
  | .ok () s | .brk _ s | .cont _ s | .ret _ s => decide (get s = a)
  | .stuck => true

/-- `for (x of a) b` from the element `i` of the array `get s`: each iteration sets `x` with `set` to
the next element and runs `b`; an iteration that changes the array is stuck. -/
def forOf {α : Type} [DecidableEq α] (labels : List String) (get : σ → Array α) (set : σ → α → σ)
    (b : SM σ ρ Unit) (i : Nat) : SM σ ρ Unit := fun s =>
  if h : i < (get s).size then
    if keepsArr get (get s) (b (set s (get s)[i])) then
      afterBody labels (fun s₂ => if heq : get s₂ = get s then forOf labels get set b (i + 1) s₂ else .stuck)
        (b (set s (get s)[i]))
    else .stuck
  else .ok () s
termination_by s => (get s).size - i
decreasing_by rw [heq]; omega

theorem forOf_eq {α : Type} [DecidableEq α] (labels : List String) (get : σ → Array α) (set : σ → α → σ)
    (b : SM σ ρ Unit) (i : Nat) (s : σ) : forOf labels get set b i s =
      if h : i < (get s).size then
        if keepsArr get (get s) (b (set s (get s)[i])) then
          afterBody labels (fun s₂ => if get s₂ = get s then forOf labels get set b (i + 1) s₂ else .stuck)
            (b (set s (get s)[i]))
        else .stuck
      else .ok () s := by
  rw [forOf]; simp only [dite_eq_ite]

theorem whileLoop_eq (labels : List String) (μ : σ → Nat) (c : SM σ ρ Bool) (b : SM σ ρ Unit)
    (s : σ) : whileLoop labels μ c b s = match c s with
      | .ok true s₁ => afterBody labels (fun s₂ =>
          if μ s₂ < μ s then whileLoop labels μ c b s₂ else .stuck) (b s₁)
      | .ok false s₁ => .ok () s₁
      | .brk l s₁ => .brk l s₁
      | .cont l s₁ => .cont l s₁
      | .ret r s₁ => .ret r s₁
      | .stuck => .stuck := by
  rw [whileLoop]

theorem forLoop_eq (labels : List String) (μ : σ → Nat) (c : SM σ ρ Bool) (u b : SM σ ρ Unit)
    (s : σ) : forLoop labels μ c u b s = match c s with
      | .ok true s₁ => afterBody labels (fun s₂ =>
          match u s₂ with
          | .ok () s₃ => if μ s₃ < μ s then forLoop labels μ c u b s₃ else .stuck
          | .brk l s₃ => .brk l s₃
          | .cont l s₃ => .cont l s₃
          | .ret r s₃ => .ret r s₃
          | .stuck => .stuck) (b s₁)
      | .ok false s₁ => .ok () s₁
      | .brk l s₁ => .brk l s₁
      | .cont l s₁ => .cont l s₁
      | .ret r s₁ => .ret r s₁
      | .stuck => .stuck := by
  rw [forLoop]

end SM

/-! ## Checked integer operations -/

/-- `k < b` on integers, decided for a nonnegative `k` by `k.toNat < b.toNat`: the instance of the
models' bounds and of what `simp` makes of them. `Int.decLt` decides `0 ≤ b - (k + 1)`, which the
kernel computes for `k = ↑n` and a literal `b` by `Nat.sub (n + 1) b`, a recursion on `b` that
exceeds the kernel's depth for array bounds; this instance compares `n` with `b.toNat` and stops
at the variable `n`. -/
instance (priority := high) decLtLit (k b : Int) : Decidable (k < b) :=
  if h : 0 ≤ k then decidable_of_iff (k.toNat < b.toNat) (by omega) else Int.decLt k b

/-- A decision of `k < b` by `Int.decLt`, as lemmas outside the models state it, is the models'. -/
@[simp] theorem decide_intDecLt (k b : Int) : @decide (k < b) (Int.decLt k b) = decide (k < b) :=
  decide_eq_decide.2 Iff.rfl

/-- An integer exactly representable as a Number, beyond which a model is stuck. -/
@[inline] def safe (k : Int) : Option Int := if k.natAbs ≤ 2^53 then some k else none

@[inline] def iadd (a b : Int) : Option Int := safe (a + b)
@[inline] def isub (a b : Int) : Option Int := safe (a - b)
/-- `a * b`, stuck where the product is the negative zero. -/
@[inline] def imul (a b : Int) : Option Int :=
  if a * b = 0 ∧ decide (a < 0) ≠ decide (b < 0) then none else safe (a * b)

/-- `a >> 1` for a 32-bit integer `a`: division by 2, rounding down. -/
@[inline] def isar1 (a : Int) : Option Int :=
  if -2^31 ≤ a ∧ a < 2^31 then some (a / 2) else none

/-- `a >>> 1` for an unsigned 32-bit integer. -/
@[inline] def iushr1 (a : Int) : Option Int :=
  if 0 ≤ a ∧ a < 2^32 then some (a / 2) else none

/-- `Math.floor(a / 2)`. -/
@[inline] def ihalf (a : Int) : Option Int := if a.natAbs ≤ 2^53 then some (a / 2) else none

/-! ## Arrays -/

/-- `a[k]`: `none` outside the array, which reads `undefined`. -/
@[inline] def idx {α : Type} (a : Array α) (k : Int) : Option α :=
  if h : 0 ≤ k ∧ k.toNat < a.size then some a[k.toNat] else none

/-- `a[k]` at an integer key below `2^32 - 1`, the keys whose reads the translation models: the
element, or `none` for `undefined` at a negative key or beyond the end. Other keys are stuck. -/
@[inline] def read {α : Type} (a : Array α) (k : Int) : Option (Option α) :=
  if 0 ≤ k ∧ k < 2^32 - 1 then some (idx a k) else none

/-- `===` between an array read and a Number. -/
@[inline] def eqU : Option Number → Number → Bool
  | some n, t => Number.equal n t
  | none, _ => false

/-- An array element as arithmetic and comparisons read it: `undefined` is NaN. -/
@[inline] def num : Option Number → Number
  | some n => n
  | none => Number.nan

/-- `a[k] = v` inside the array. -/
@[inline] def upd {α : Type} (a : Array α) (k : Int) (v : α) : Option (Array α) :=
  if 0 ≤ k ∧ k.toNat < a.size then some (a.set! k.toNat v) else none

/-- `a.length`. -/
@[inline] def len {α : Type} (a : Array α) : Int := a.size

/-- `a.pop()`: the last element, `undefined` for an empty array, and the array without it. -/
@[inline] def popA {α : Type} (a : Array α) : Option (Option α × Array α) := some (a.back?, a.pop)

/-- `a.shift()`: the first element, `undefined` for an empty array, and the array without it. -/
@[inline] def shiftA {α : Type} (a : Array α) : Option (Option α × Array α) := some (a[0]?, a.extract 1 a.size)

/-- The truthiness of a Number: neither zero nor NaN. -/
@[inline] def truthyN (n : Number) : Bool := !(n.isZero || n.isNaN)

/-- The truthiness of an array read, where `undefined` is falsy. -/
@[inline] def truthyU : Option Number → Bool
  | some n => truthyN n
  | none => false

/-! ## Comparisons, as JavaScript's operators on Numbers -/

@[inline] def lt (a b : Number) : Bool := Number.lessThan a b == some true
@[inline] def gt (a b : Number) : Bool := Number.lessThan b a == some true
@[inline] def le (a b : Number) : Bool := Number.lessThan b a == some false
@[inline] def ge (a b : Number) : Bool := Number.lessThan a b == some false
@[inline] def eq (a b : Number) : Bool := Number.equal a b

end JS.Shallow
