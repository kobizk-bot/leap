import JS.Verify
import JS.Verify.Lib

/-!
# `uniq`

`uniq` pushes each element that the result does not include yet, under the key `0` for a signed zero. The postconditions say that the result includes every element, that every element of the result is in the array, and that no element of the result occurs before it. `uniq_push` gives the step of the loop invariant for a push; SameValueZero relates a signed zero to the key `0`.
-/

namespace EsToolkit

verify_ts "../estoolkit/uniq.ts"

open JS.Shallow

/-- Appending a key that the result does not include yet, SameValueZero-equal to the element at
`i`, keeps the invariant of `uniq`. -/
theorem uniq_push (arr result : Array JS.Number) (i : Nat) (k : JS.Number) (hi : i < arr.size)
    (hk : k.sameValueZero arr[i] = true) (hnot : includesA result k = false)
    (hcov : ∀ j : Nat, j < i → includesA result arr[j]! = true)
    (hfrom : ∀ j : Nat, ∀ h : j < result.size, includesA arr result[j] = true)
    (hnd : ∀ j : Nat, ∀ h : j < result.size, (!includesA (result.extract 0 j) result[j]) = true) :
    (∀ j : Nat, j < i + 1 → includesA (result.push k) arr[j]! = true) ∧
    (∀ j : Nat, ∀ h : j < result.size + 1, includesA arr ((result.push k)[j]'(by simpa using h)) = true) ∧
    (∀ j : Nat, ∀ h : j < result.size + 1,
      (!includesA ((result.push k).extract 0 j) ((result.push k)[j]'(by simpa using h))) = true) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [includesA_push]
    rcases Nat.lt_or_ge j i with h | h
    · simp [hcov j h]
    · obtain rfl : j = i := by omega
      simp [getElem!_pos arr j hi, hk]
  · rcases Nat.lt_or_ge j result.size with h | h
    · rw [Array.getElem_push_lt h]; exact hfrom j h
    · obtain rfl : j = result.size := by omega
      rw [Array.getElem_push_eq, includesA_congr arr hk]
      exact includesA_of_mem (Array.getElem_mem hi)
  · rcases Nat.lt_or_ge j result.size with h | h
    · rw [Array.getElem_push_lt h, Array.extract_push, ite_eq_left (by omega)]
      exact hnd j h
    · obtain rfl : j = result.size := by omega
      rw [Array.getElem_push_eq, Array.extract_push, ite_eq_left (by omega), Array.extract_size, hnot]
      rfl

theorem uniq.loop_1.preserved := by
  simp only [SM.ForStep, uniq.loop_1.cond, uniq.loop_1.body, uniq.loop_1.measure,
    uniq.loop_1.frame, uniq.loop_1.invariant, uniq.loop_1.update] at *
  ts_exec []
  all_goals
    have hidx : s.i.toNat < s.arr.size := by omega
    have hcov : ∀ j : Nat, (j : Int) < s.i → includesA s.result s.arr[j]! = true := ‹_›
    have hcov' : ∀ j : Nat, j < s.i.toNat → includesA s.result s.arr[j]! = true := fun j hj => hcov j (by omega)
    have hfrom : ∀ j : Nat, ∀ h : j < s.result.size, includesA s.arr s.result[j] = true := ‹_›
    have hnd : ∀ j : Nat, ∀ h : j < s.result.size, (!includesA (s.result.extract 0 j) s.result[j]) = true := ‹_›
    have hlen : (s.result.size : Int) ≤ s.i := ‹_›
  all_goals first
    | -- the key is `0`, for an element equal to `0`
      (have hz : ((JS.Shallow.eq s.arr[s.i.toNat] (JS.Number.ofInt 0)) != false) = true := ‹_›
       have hk : (JS.Number.ofInt 0).sameValueZero s.arr[s.i.toNat] = true := by
         simp only [JS.Number.sameValueZero, Bool.or_eq_true]
         right; rw [JS.Number.equal_symm]; simpa [JS.Shallow.eq] using hz
       first
        | (have hnot : includesA s.result (JS.Number.ofInt 0) = false := by
             have : (!includesA s.result (JS.Number.ofInt 0)) = true := ‹_›; simpa using this
           obtain ⟨h1, h2, h3⟩ := uniq_push s.arr s.result s.i.toNat _ hidx hk hnot hcov' hfrom hnd
           refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, ⟨⟨⟨by omega, by simp; omega⟩, fun j hj => h1 j (by omega)⟩, fun j hj => h2 j (by simpa using hj)⟩, fun j hj => h3 j (by simpa using hj)⟩, by omega⟩)
        | (have hin : includesA s.result (JS.Number.ofInt 0) = true := by
             have : ¬(!includesA s.result (JS.Number.ofInt 0)) = true := ‹_›; simpa using this
           refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, fun j hj => ?_⟩, hfrom⟩, hnd⟩, by omega⟩
           rcases (by omega : j < s.i.toNat ∨ j = s.i.toNat) with h | rfl
           · exact hcov' j h
           · rw [getElem!_pos s.arr s.i.toNat hidx, ← includesA_congr _ hk]; exact hin))
    | -- the key is the element itself
      (have hk : s.arr[s.i.toNat].sameValueZero s.arr[s.i.toNat] = true := Number.sameValueZero_self _
       first
        | (have hnot : includesA s.result s.arr[s.i.toNat] = false := by
             have : (!includesA s.result s.arr[s.i.toNat]) = true := ‹_›; simpa using this
           obtain ⟨h1, h2, h3⟩ := uniq_push s.arr s.result s.i.toNat _ hidx hk hnot hcov' hfrom hnd
           refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, ⟨⟨⟨by omega, by simp; omega⟩, fun j hj => h1 j (by omega)⟩, fun j hj => h2 j (by simpa using hj)⟩, fun j hj => h3 j (by simpa using hj)⟩, by omega⟩)
        | (have hin : includesA s.result s.arr[s.i.toNat] = true := by
             have : ¬(!includesA s.result s.arr[s.i.toNat]) = true := ‹_›; simpa using this
           refine ⟨⟨⟨‹_›, by omega, by omega, by omega⟩, ⟨⟨⟨by omega, by omega⟩, fun j hj => ?_⟩, hfrom⟩, hnd⟩, by omega⟩
           rcases (by omega : j < s.i.toNat ∨ j = s.i.toNat) with h | rfl
           · exact hcov' j h
           · rw [getElem!_pos s.arr s.i.toNat hidx]; exact hin))

end EsToolkit
