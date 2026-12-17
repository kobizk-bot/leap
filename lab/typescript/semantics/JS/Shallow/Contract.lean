import JS.Shallow.Throw
import JS.Types.Metatheory.NumberKey

/-!
# Contract vocabulary

What contract expressions read beyond the models: the returned value of a call of a function that
may throw, and `Number.isSafeInteger`.
-/

namespace JS.Shallow

/-- The returned value of a call of a function that may throw; `default` for a thrown exception. -/
def Thrown.result {α : Type} [Inhabited α] : Thrown α → α
  | .ret a => a
  | .throw => default

@[simp] theorem Thrown.result_ret {α : Type} [Inhabited α] (a : α) : (Thrown.ret a).result = a := rfl

/-- `Number.isSafeInteger(n)`: an integral Number of magnitude at most `2^53 - 1`, either zero
included. -/
def isSafeInteger (n : Number) : Bool :=
  match n.toRat? with
  | some r => r.den == 1 && r.num.natAbs ≤ 2^53 - 1
  | none => false

/-- A safe integer at least `1` is the Number of an integer. -/
theorem eq_ofInt_of_isSafeInteger {x : Number} (h : isSafeInteger x = true)
    (h1 : Number.lessThan x (.ofNat 1) = some false) : ∃ k : Int, 1 ≤ k ∧ k.natAbs ≤ 2^53 - 1 ∧ x = .ofInt k := by
  unfold isSafeInteger at h
  cases hx : x.toRat? with
  | none => simp [hx] at h
  | some r =>
    simp only [hx, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hd, hn⟩ := h
    have hr : r = (r.num : Rat) := Rat.ext (by simp) (by simp [hd])
    simp only [Number.lessThan, Number.isNaN_of_toRat? hx, Number.isNaN_ofNat, Bool.or_false, Bool.false_eq_true,
      ↓reduceIte, hx, Number.toRat?_ofNat (show 1 ≤ 2^53 by decide), Option.some.injEq, decide_eq_false_iff_not] at h1
    rw [hr] at h1 hx
    have h1' : 1 ≤ r.num := by
      have : ¬ (r.num : Rat) < ((1 : Nat) : Rat) := h1
      rw [show ((1 : Nat) : Rat) = ((1 : Int) : Rat) by rfl, Rat.intCast_lt_intCast] at this
      omega
    refine ⟨r.num, h1', by omega, ?_⟩
    have hx' : x.toRat? = some ((r.num.toNat : Nat) : Rat) := by
      rw [hx, show ((r.num.toNat : Nat) : Rat) = ((r.num.toNat : Int) : Rat) by rfl, Int.toNat_of_nonneg (by omega)]
    rw [Number.eq_ofNat_of_toRat hx' (by omega) (by omega), Number.ofNat_eq_ofInt, Int.toNat_of_nonneg (by omega)]

end JS.Shallow
