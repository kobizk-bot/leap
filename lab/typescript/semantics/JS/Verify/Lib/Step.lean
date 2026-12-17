import JS.Shallow
import JS.Verify.Lib.Callback

/-!
# Index steps

A loop that advances a counter `i` extends what its invariant states of the prefix `xs[0..i)` or of
an index range by the element at `i`. The `ts_step` rules rewrite the successor of a nonnegative
integer counter to the natural index `i.toNat + 1`, a prefix up to it to the prefix up to `i` with the
element at `i` pushed, filters of a push, an integer index read as a Number to the natural one, and
reads after a write.
Their hypotheses are bounds that `omega` proves.
-/

namespace JS.Verify.Lib

open JS JS.Shallow

@[ts_step] theorem toNat_add_one {i : Int} (h : 0 ≤ i) : (i + 1).toNat = i.toNat + 1 := by omega

@[ts_step] theorem toNat_sub_one {i : Int} (h : 0 < i) : (i - 1).toNat = i.toNat - 1 := by omega

@[ts_step] theorem extract_zero_succ {α : Type} (xs : Array α) {n : Nat} (h : n < xs.size) :
    xs.extract 0 (n + 1) = (xs.extract 0 n).push xs[n] := by
  rw [Array.push_extract_getElem]; simp

theorem filterI_push {α : Type} (xs : Array α) (f : α → Nat → Bool) (x : α) :
    filterI (xs.push x) f = if f x xs.size then (filterI xs f).push x else filterI xs f := by
  have h := filterI_extract_succ (xs.push x) f (i := xs.size) (by simp)
  simp only [Array.extract_push, Array.getElem_push_eq, Nat.not_succ_le_self, ite_false] at h
  simpa using h

/-- `Array.filter` over the whole array, as simplification leaves it when the array's size is
rewritten in the explicit bound. -/
@[ts_step] theorem filter_stop {α : Type} (p : α → Bool) (xs : Array α) {n : Nat} (h : xs.size = n) :
    xs.filter p 0 n = xs.filter p := by
  subst h; rfl

attribute [ts_step] filterI_push Array.filter_push Array.extract_push Number.ofInt_eq_ofNat_toNat Nat.min_eq_left Nat.sub_zero

@[ts_step] theorem getElem!_of_lt {α : Type} [Inhabited α] (xs : Array α) {k : Nat} (h : k < xs.size) :
    xs[k]! = xs[k] := getElem!_pos xs k h

@[ts_step] theorem getElem_setIfInBounds_eq {α : Type} (xs : Array α) {i k : Nat} (v : α)
    (hk : k < (xs.setIfInBounds i v).size) :
    (xs.setIfInBounds i v)[k] = if i = k then v else xs[k]'(by simpa using hk) := by
  rw [Array.getElem_setIfInBounds]

attribute [ts_step] Array.set!_eq_setIfInBounds Array.size_setIfInBounds Array.size_push Array.size_extract

end JS.Verify.Lib
