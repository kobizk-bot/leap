import JS.Shallow.Map
import JS.Verify.Lib.Shallow

/-!
# Arrays of arrays

The models of `new Array(n).fill(0).map(() => new Array(m).fill(w))`, `a[i][j]` and
`a[i][j] = v` at natural indices within bounds.
-/

namespace JS.Verify.Lib

open JS JS.Shallow

theorem fill2_of {α : Type} {n m : Int} (hn : 0 ≤ n ∧ n < 2^32) (hm : 0 ≤ m ∧ m < 2^32) (w : α) :
    fill2 n m w = some (Array.replicate n.toNat (Array.replicate m.toNat w)) := by
  unfold fill2; split
  · rfl
  · omega

theorem read2_of {a : Array (Array Number)} {i j : Int} (hi : 0 ≤ i ∧ i.toNat < a.size)
    (hj : 0 ≤ j ∧ j.toNat < a[i.toNat]!.size) (hs : a[i.toNat]!.size < 2^32) :
    read2 a i j = some (some a[i.toNat]![j.toNat]!) := by
  have hai : a[i.toNat]! = a[i.toNat] := getElem!_pos a i.toNat hi.2
  rw [hai] at hj hs ⊢
  simp [read2, hi, JS.Shallow.read, idx, hj]; omega

theorem upd2_of {a : Array (Array Number)} {i j : Int} (hi : 0 ≤ i ∧ i.toNat < a.size)
    (hj : 0 ≤ j ∧ j.toNat < a[i.toNat]!.size) (v : Number) :
    upd2 a i j v = some (a.set! i.toNat (a[i.toNat]!.set! j.toNat v)) := by
  have hai : a[i.toNat]! = a[i.toNat] := getElem!_pos a i.toNat hi.2
  rw [hai] at hj ⊢
  simp [upd2, hi, upd, hj]

theorem getElem!_replicate {α : Type} [Inhabited α] {n i : Nat} (h : i < n) (v : α) :
    (Array.replicate n v)[i]! = v := by
  rw [getElem!_pos _ i (by simpa using h)]; simp

theorem getElem!_set!_self {α : Type} [Inhabited α] (a : Array α) {i : Nat} (hi : i < a.size) (v : α) :
    (a.set! i v)[i]! = v := by
  simp [Array.set!_eq_setIfInBounds, hi]

theorem getElem!_set!_ne {α : Type} [Inhabited α] (a : Array α) {i j : Nat} (h : i ≠ j) (v : α) :
    (a.set! i v)[j]! = a[j]! := by
  simp only [Array.set!_eq_setIfInBounds, getElem!_def, Array.getElem?_setIfInBounds_ne h]

theorem size_set! {α : Type} (a : Array α) (i : Nat) (v : α) : (a.set! i v).size = a.size := by
  simp [Array.set!_eq_setIfInBounds]

end JS.Verify.Lib
